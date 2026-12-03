#!/usr/bin/env python3
"""Compile the declarations in claims.json and check their proofs in two kernels."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

LAB = Path(__file__).resolve().parent.parent
VERIFY = LAB / "experiments/semiotic-4/verification"
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)+")
MODULE = re.compile(r"(?:[A-Za-z0-9_-]+/)+[A-Za-z][A-Za-z0-9_]*\.lean")


def registered():
    roots = {}
    claims = json.loads((LAB / "claims.json").read_text())
    if not claims:
        raise ValueError("empty family registry")
    for family, entries in claims.items():
        if not re.fullmatch(r"[a-z][a-z0-9-]*", family) or not isinstance(entries, list) or not entries:
            raise ValueError(f"invalid or empty family: {family}")
        for entry in entries:
            if set(entry) != {"module", "theorems"} or not MODULE.fullmatch(entry["module"]):
                raise ValueError(f"invalid proof module for {family}")
            file = (VERIFY / entry["module"]).resolve(strict=True)
            names = entry["theorems"]
            if not file.is_relative_to(VERIFY) or not isinstance(names, list) or not names:
                raise ValueError(f"missing theorem roots for {family}")
            for name in names:
                if not NAME.fullmatch(name):
                    raise ValueError(f"invalid declaration name: {name}")
                roots.setdefault(file, set()).add(name)
    return claims, roots


def audit(work):
    claims, roots = registered()
    policy = VERIFY / "proofs/AxiomPolicy.lean"
    sources = sorted({p.parent for p in [*roots, policy]})
    # Lean's parser resolves import headers, including multiline imports. Use the
    # package sources corresponding to the compiled libraries in the pinned cache.
    packages = []
    for path in os.environ.get("LEAN_PATH", "").split(os.pathsep):
        build = Path(path)
        if build.parts[-4:] == (".lake", "build", "lib", "lean"):
            packages.append(build.parents[3])
    env = os.environ.copy()
    env["LEAN_SRC_PATH"] = os.pathsep.join(map(str, [*sources, *packages]))
    env["LEAN_PATH"] = str(work) + os.pathsep + env.get("LEAN_PATH", "")
    compiled = {}

    def build(file):
        module = file.stem
        if module in compiled:
            if compiled[module] != file:
                raise ValueError(f"two lab sources declare module {module}")
            return
        deps = subprocess.check_output(["lean", "--src-deps", file], cwd=work, env=env, text=True)
        for name in deps.splitlines():
            source = Path(name).resolve()
            if source.is_relative_to(VERIFY):
                build(source)
        shutil.copyfile(file, work / file.name)
        subprocess.run(["lean", "-DwarningAsError=true", "-o", module + ".olean", file.name],
                       cwd=work, env=env, check=True)
        compiled[module] = file

    build(policy)
    for source in roots:
        build(source)

    # Check the declaration *kind* and its defining module. A valid theorem
    # imported by the claimed file is insufficient to establish provenance.
    lines = [f"import {source.stem}" for source in sorted([*roots, policy])]
    lines += ["open Lean", """
def checkRoots (modName : Name) (names : List Name) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  for name in names do
    let some info := env.find? name | throwError "missing theorem {name}"
    unless info.isTheorem do throwError "{name} is not a theorem"
    let some idx := env.getModuleIdxFor? name | throwError "missing defining module for {name}"
    unless env.header.moduleNames[idx]! == modName do
      throwError "{name} belongs to {env.header.moduleNames[idx]!}, expected {modName}"
  auditGuarantees names
"""]
    all_names = []
    for module, names in sorted(roots.items()):
        all_names.extend(sorted(names))
        literals = ", ".join("``" + n for n in sorted(names))
        lines.append(f"run_cmd checkRoots `{module.stem} [{literals}]")
    (work / "ClaimAudit.lean").write_text("\n".join(lines) + "\n")
    subprocess.run(["lean", "-DwarningAsError=true", "-o", "ClaimAudit.olean", "ClaimAudit.lean"],
                   cwd=work, env=env, check=True)
    subprocess.run(["sh", VERIFY / "recheck-export.sh", "ClaimAudit", *all_names],
                   cwd=work, env=env, check=True)
    print(f"Audited {len(all_names)} distinct theorem roots in {len(roots)} modules for {len(claims)} families.")


if __name__ == "__main__":
    with TemporaryDirectory(prefix="semiotic-claims-") as directory:
        audit(Path(directory).resolve())

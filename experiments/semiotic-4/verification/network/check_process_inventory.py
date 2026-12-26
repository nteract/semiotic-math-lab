"""Replay the shipping network binary against the ProcessInventory Lean scan."""
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def cases():
    # Arrival and departure ties, an empty interval, two simultaneous
    # departures, a prefix deficit, an idle lane and a wide timestamp.
    edges = [(0, 1, 0, 3, 7), (1, 2, 3, 4, 7), (2, 1, 6, 8, 3),
             (1, 0, 10, 14, 2), (1, 2, 10, 13, 1), (0, 1, 14, 4294967295, 1)]
    for length in range(len(edges)+1):
        for reverse in [False, True]:
            selected = edges[:length]
            if reverse:
                selected.reverse()
            yield dict(kind="process", nodes=[dict(id=str(i)) for i in range(4)],
                       edges=[dict(id=str(i), source=str(a), target=str(b), value=v, startTime=t, endTime=u)
                              for i, (a, b, t, u, v) in enumerate(selected)])


def scan_claim(events, lane):
    changes = [e[2] for e in sorted(events)]
    initial, final, peak = (lane[k] for k in ("opening", "closing", "peak"))
    if any(type(x) is not int or x < 0 for x in (initial, final, peak)):
        raise ValueError("invalid stock")
    levels = []
    for t, _, delta in sorted(events):
        if not levels or levels[-1][0] != t:
            levels.append([t, levels[-1][1] if levels else initial])
        levels[-1][1] += delta
    if levels != lane["levels"]:
        raise ValueError("wrong stock after event")
    return (f"example : scan 0 0 0 {changes} = "
            f"({final-initial}, {-initial}, {peak-initial}) := by decide +kernel\n")


def check(binary, requests):
    claims = []
    for request in requests:
        report = json.loads(subprocess.check_output([binary, "author"], input=json.dumps(request).encode()))
        scene = report["candidates"][report["ranking"]["selected"]]["scene"]
        lanes = scene["inventory"]["lanes"]
        if [n["id"] for n in scene["nodes"]] != [n["id"] for n in request["nodes"]] or len(lanes) != len(request["nodes"]):
            raise ValueError("wrong lanes")
        for node, lane in zip(request["nodes"], lanes):
            incoming = [(e["endTime"], 0, e["value"]) for e in request["edges"] if e["target"] == node["id"]]
            outgoing = [(e["startTime"], 1, -e["value"]) for e in request["edges"] if e["source"] == node["id"]]
            claims.append(scan_claim(incoming + outgoing, lane))
    if not claims:
        raise ValueError("expected at least one lane")
    with TemporaryDirectory() as directory:
        root = Path(directory)
        env = dict(os.environ, LEAN_PATH=directory + os.pathsep + os.environ.get("LEAN_PATH", ""))
        subprocess.run(["lean", "-DwarningAsError=true", "-o", root / "ProcessInventory.olean",
                        "ProcessInventory.lean"], cwd=HERE, check=True, env=env)
        (root / "Replay.lean").write_text("import ProcessInventory\nopen ProcessInventory\n" + "".join(claims))
        subprocess.run(["lean", "-DwarningAsError=true", "Replay.lean"], cwd=root, check=True, env=env)
    print(f"Lean replayed {len(claims)} lane balances against {binary}")


if __name__ == "__main__":
    check(sys.argv[1], map(json.loads, sys.stdin) if "--stdin" in sys.argv else cases())

import assert from "node:assert/strict"
import { execFileSync } from "node:child_process"
import { mkdirSync, mkdtempSync, readFileSync, rmSync } from "node:fs"
import { tmpdir } from "node:os"
import { join, resolve } from "node:path"
import { fileURLToPath } from "node:url"

const lab = fileURLToPath(new URL("../", import.meta.url))
const [input, destination, candidate] = process.argv.slice(2)
assert(input && destination, "Usage: node tools/prepare.mjs PINNED_RUNTIME_CHECKOUT NEW_DIRECTORY")
const runtime = resolve(input)
const staging = resolve(destination)
const lock = JSON.parse(readFileSync(join(lab, "runtime.lock.json")))
assert.equal(lock.repository, "nteract/semiotic")
assert.match(lock.commit, /^[0-9a-f]{40}$/)
const head = execFileSync("git", ["-C", runtime, "rev-parse", "HEAD"], {encoding: "utf8"}).trim()
if (candidate !== undefined) assert.match(candidate, /^[0-9a-f]{40}$/)
assert.equal(head, candidate ?? lock.commit, "Unexpected runtime source revision")
mkdirSync(staging) // Refuse to overwrite an existing directory.
// BSD tar may exit successfully at its end marker before consuming Git's final
// padding. A file also avoids retaining either whole repository archive in RAM.
function extract(repository, revision, paths = []) {
  const temporary = mkdtempSync(join(tmpdir(), "semiotic-source-"))
  try {
    const archive = join(temporary, "source.tar")
    execFileSync("git", ["-C", repository, "archive", "--output", archive, revision, "--", ...paths])
    execFileSync("tar", ["-xf", archive, "-C", staging])
  } finally {
    rmSync(temporary, {recursive: true, force: true})
  }
}
extract(runtime, head)
for (const path of JSON.parse(readFileSync(join(lab, "tools/relocated.json")))) {
  assert.match(path, /^(experiments\/semiotic-4|rfcs)\//)
  assert(!path.split("/").includes(".."))
  rmSync(join(staging, path), {force: true})
}
extract(lab, "HEAD", ["experiments", "rfcs"])
console.log("Prepared offline lab against", head, "in", staging)

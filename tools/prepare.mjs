import assert from "node:assert/strict"
import { execFileSync } from "node:child_process"
import { mkdirSync, readFileSync, rmSync } from "node:fs"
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
const archive = execFileSync("git", ["-C", runtime, "archive", head], {maxBuffer: 512 * 1024 * 1024})
execFileSync("tar", ["-xf", "-", "-C", staging], {input: archive})
for (const path of JSON.parse(readFileSync(join(lab, "tools/relocated.json")))) {
  assert.match(path, /^(experiments\/semiotic-4|rfcs)\//)
  assert(!path.split("/").includes(".."))
  rmSync(join(staging, path), {force: true})
}
const research = execFileSync("git", ["-C", lab, "archive", "HEAD", "--", "experiments", "rfcs"], {maxBuffer: 128 * 1024 * 1024})
execFileSync("tar", ["-xf", "-", "-C", staging], {input: research})
console.log("Prepared offline lab against", head, "in", staging)

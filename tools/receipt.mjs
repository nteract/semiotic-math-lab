import assert from "node:assert/strict"
import { createHash } from "node:crypto"
import { readFileSync, readdirSync, writeFileSync } from "node:fs"
import { join, resolve } from "node:path"
import { fileURLToPath } from "node:url"

const lab = fileURLToPath(new URL("../", import.meta.url))
const prefix = "experiments/semiotic-4"
const runtime = join(resolve(process.argv[2]), prefix)
const mode = process.argv[3] ?? "--check"
assert(["--check", "--record", "--stamp"].includes(mode))
const pin = JSON.parse(readFileSync(join(lab, "runtime.lock.json")))
const legacy = "c5c9c4df2df386a4f89abbe55e360745860e6159"
const sha = body => createHash("sha256").update(body).digest("hex")
function list(dir) {
  return readdirSync(dir, {withFileTypes: true}).filter(e => !["target", ".git"].includes(e.name))
    .flatMap(e => e.isDirectory() ? list(join(dir, e.name)) : [join(dir, e.name)])
}
const inputs = list(join(runtime,"crates")).filter(path => /\.(rs|toml|lock)$/.test(path))
inputs.push(...["Cargo.toml","Cargo.lock","rust-toolchain.toml"].map(path=>join(runtime,path)))
const digest = sha(inputs.map(path=>path.slice(runtime.length+1)).sort().map(path=>path+" "+sha(readFileSync(join(runtime,path)))+"\n").join(""))
const generators = {
  "packages/browser/src/worker-policy.ts": ["worker/Policy","worker/Emit"],
  "packages/browser/src/worker-post.ts": ["worker/Policy","worker/Registry","worker/Dispatch","worker/DispatchEmit"],
  "packages/browser/src/frame-policy.ts": ["worker-frame/Policy","worker-frame/Emit"],
  "packages/layout-feed/attachment.mjs": ["attachment/Attachment","attachment/Emit"],
}
const policies = {}
for (const [file,modules] of Object.entries(generators)) {
  const sources = modules.map(m => "verification/"+m+".lean")
  const sourceSha256 = sha(sources.map(p=>p+" "+sha(readFileSync(join(lab,prefix,p)))+"\n").join(""))
  const header = "// semiotic-math-lab source SHA-256 "+sourceSha256+"\n"
  const original = readFileSync(join(runtime,file),"utf8")
  const body = original.replace(/^\/\/ semiotic-math-lab source SHA-256 [0-9a-f]{64}\n/, "")
  if(mode === "--stamp") writeFileSync(join(runtime,file),header+body)
  else if(pin.commit !== legacy || body !== original) assert.equal(original,header+body,file)
  policies[file] = {sourceSha256, bodySha256:sha(body), sources}
}
if(mode !== "--stamp") {
  const claims = JSON.parse(readFileSync(join(lab,"claims.json")))
  for (const entries of Object.values(claims)) {
    assert(Array.isArray(entries) && entries.length > 0, "Each family needs a formal claim")
    for (const {module, theorems} of entries) {
      assert.match(module, /^(?:[A-Za-z0-9_-]+\/)+[A-Za-z][A-Za-z0-9_]*\.lean$/)
      assert(readFileSync(join(lab, prefix, "verification", module)).length > 0)
      assert(Array.isArray(theorems) && theorems.length > 0)
      for (const name of theorems) assert.match(name, /^[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)+$/)
    }
  }
  const receipt = {version:2, runtimeCommit:pin.commit, runtimeSha256:digest, policies, claims}
  const path = join(lab,"receipt.json")
  if(mode === "--record") writeFileSync(path, JSON.stringify(receipt,null,2)+"\n")
  else assert.deepEqual(receipt, JSON.parse(readFileSync(path)), "The certified sources or exported policies differ")
}

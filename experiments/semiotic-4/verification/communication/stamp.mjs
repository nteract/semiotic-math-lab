import { createHash } from "node:crypto"
import { readFileSync } from "node:fs"
import { join } from "node:path"

const [directory, body] = process.argv.slice(2)
const digest = (bytes) => createHash("sha256").update(bytes).digest("hex")
const sources = ["Grounding.lean", "Emit.lean"].map((name) =>
  "verification/communication/" + name + " " + digest(readFileSync(join(directory, name))) + "\n"
).join("")
process.stdout.write("// semiotic-math-lab source SHA-256 " + digest(sources) + "\n" + readFileSync(body, "utf8"))

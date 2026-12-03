import assert from "node:assert/strict"
import { readFileSync } from "node:fs"
import { pathToFileURL } from "node:url"

const [source, vectorFile] = process.argv.slice(2)
const { groundingDecision } = await import(pathToFileURL(source))
const cases = JSON.parse(readFileSync(vectorFile, "utf8"))
const decisions = new Set()
for (const [sameSource, complete, needsComplete, needsNumeric, matched, required, numeric, expected] of cases) {
  const observation = { sameSource, complete, needsComplete, needsNumeric, matched, required, numeric }
  assert.equal(groundingDecision(observation), expected, JSON.stringify(observation))
  decisions.add(expected)
}
assert.deepEqual([...decisions].sort(), ["answered", "incomplete", "non-numeric", "not-found", "stale-source"])
console.log("Checked", cases.length, "Lean evaluations against executable JavaScript")

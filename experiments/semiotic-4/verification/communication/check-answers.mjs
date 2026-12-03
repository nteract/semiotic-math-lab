import assert from "node:assert/strict"
import { execFileSync } from "node:child_process"
import { pathToFileURL } from "node:url"

const [renderer, answers] = process.argv.slice(2)
const { answerChart, observeChartAnswer } = await import(pathToFileURL(answers))
const inputs = [
  { id: "A", x: 1, y: 0 }, { id: "B", x: 3, y: null },
  { id: "C", x: 2, y: 22 }, { id: "D", x: 3, y: 22 }
]
const nativeSource = { version: 3, chart: "line", plot: { width: 120, height: 80 }, rows: inputs }
const sourceId = "certification-line"
function scene(offset, limit) {
  const bytes = execFileSync(renderer, ["semantics", String(offset), String(limit)], { input: JSON.stringify(nativeSource) })
  return JSON.parse(bytes.toString())
}
let cases = 0
function check(page, question, expected, citations, revision) {
  const request = { sourceId, question, ...(revision === undefined ? {} : { expectedRevision: revision }) }
  const response = answerChart(page, request)
  assert.equal(response.status, expected, JSON.stringify(request))
  assert.deepEqual(response.citations.map(item => item.id), citations, JSON.stringify(request))
  const visible = citations.filter(id => inputs.find(row => row.id === id).y !== null)
  assert.deepEqual(response.annotations.map(item => item.pointId), expected === "answered" ? visible : [])
  if (["incomplete", "stale-source", "not-found"].includes(expected)) assert.equal(response.chart, null)
  cases++
  return response
}
const ids = [...inputs.map(row => row.id), "unknown"]
for (let offset = 0; offset < inputs.length; offset++) {
  for (let limit = 1; limit <= inputs.length; limit++) {
    const page = scene(offset, limit)
    const observed = inputs.slice(offset, offset + limit)
    const complete = observed.length === inputs.length
    for (const id of ids) {
      const present = observed.some(row => row.id === id)
      check(page, { kind: "lookup", id }, present ? "answered" : complete ? "not-found" : "incomplete", present ? [id] : [])
      check(page, { kind: "lookup", id }, "stale-source", [], 7)
      for (const right of ids) {
        const q = { kind: "compare", column: 1, left: id, right }
        const targets = [id, right]
        const matches = targets.map(t => observed.find(row => row.id === t))
        const allFound = matches.every(Boolean)
        const expected = !allFound ? complete ? "not-found" : "incomplete"
          : matches.some(row => row.y === null) ? "non-numeric" : "answered"
        check(page, q, expected, allFound ? [...new Set(targets)] : [])
      }
    }
    const extreme = check(page, { kind: "extreme", operation: "max", column: 1 },
      complete ? "answered" : "incomplete", complete ? ["C"] : [])
    if (complete) assert.deepEqual(extreme.extreme, { value: 22, tiedRows: 2 })
  }
}

const owner = { semanticScene: scene, state: () => ({ generation: 0 }) }
const question = { sourceId, question: { kind: "extreme", operation: "max", column: 1 } }
const partial = await observeChartAnswer(owner, question, { pageSize: 1, maxRows: 3 })
assert.equal(partial.status, "incomplete")
const full = await observeChartAnswer(owner, question, { pageSize: 1, maxRows: 4 })
assert.deepEqual(full.citations.map(({ id }) => id), ["C"])
assert.deepEqual(full.extreme, { value: 22, tiedRows: 2 })
const changed = await observeChartAnswer({ ...owner, semanticScene(offset, limit) {
  const page = scene(offset, limit)
  if (offset > 0) page.sourceRevision = 1
  return page
} }, question, { pageSize: 1, maxRows: 4 })
assert.equal(changed.status, "stale-source")
assert.deepEqual(changed.citations, [])
const unversioned = await observeChartAnswer({ semanticScene: scene }, question, { pageSize: 1, maxRows: 4 })
assert.equal(unversioned.status, "incomplete")
console.log("Verified", cases, "answers and four multi-page reads through native geometry and the candidate package")

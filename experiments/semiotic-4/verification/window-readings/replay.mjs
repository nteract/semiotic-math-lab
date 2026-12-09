import assert from "node:assert/strict"
import { execFileSync } from "node:child_process"
import { resolve } from "node:path"
import { pathToFileURL } from "node:url"

const [binary, module] = process.argv.slice(2)
const { answerChart, verifyChartAnswer } = await import(pathToFileURL(resolve(module)))
let answers = 0
const question = (id, quantifier, threshold) => ({
  sourceId: "sensor", question: { kind: "window-threshold", id, quantifier, threshold }
})
function capture(rows, stat, hop) {
  const request = { version: 3, chart: "line", plot: { width: 200, height: 100 },
    aggregate: { window: "hopping", stat, size: 10, hop, retain: 3 }, rows }
  return JSON.parse(execFileSync(binary, ["semantics"], { input: JSON.stringify(request) }))
}
for (const stat of ["mean", "count", "sum", "min", "max"]) {
  for (const hop of [5, 10]) {
    const rows = [[-10, -2], [-1, 4], [0, 0], [2, 10], [3, null], [6, 5], [15, 5], [20, -1]]
      .map(([x, y], i) => ({ id: String(i), x, y }))
    const page = capture(rows, stat, hop)
    for (const row of page.table.rows) {
      const w = row.details.window
      const samples = rows.filter(r => r.y !== null && r.x >= w.start && r.x < w.end).map(r => r.y)
      assert.equal(w.count, samples.length)
      for (const threshold of [-11, -2, 0, 5, 8, 10, 11]) {
        for (const quantifier of ["any", "all"]) {
          const result = answerChart(page, question(row.id, quantifier, threshold))
          const expected = quantifier === "any" ? samples.some(y => y > threshold) : samples.every(y => y > threshold)
          assert.equal(result.status, "answered")
          assert.equal(result.threshold.exceeded, expected)
          assert.deepEqual(result.threshold.window.sampleRange, { minimum: Math.min(...samples), maximum: Math.max(...samples) })
          assert.equal(result.citations[0].id, row.id)
          assert.ok(verifyChartAnswer(result, page, "sensor"))
          answers++
        }
      }
    }
  }
}
const rows = [0, 10].map((y, x) => ({ id: String(x), x, y }))
const page = capture(rows, "mean", 10)
const target = page.table.rows[0]
const request = question(target.id, "any", 8)
const original = answerChart(page, request)
assert.equal(original.threshold.exceeded, true)
const mean = target.cells[1]
target.details.window.sampleRange = { minimum: mean, maximum: mean }
assert.equal(verifyChartAnswer(original, page, "sensor"), false)
assert.equal(answerChart(page, request).threshold.exceeded, false)
delete target.details.window.sampleRange
assert.equal(answerChart(page, request).status, "incomplete")
console.log("Verified", answers, "threshold answers against their contributing native inputs and rejected substituted evidence.")

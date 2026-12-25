import assert from "node:assert/strict"
import { execFileSync } from "node:child_process"
import { resolve } from "node:path"
import { pathToFileURL } from "node:url"

// Use the runtime binaries and ledger from the assembled lab workspace.
const plot = { width: 440, height: 160 }
const runtime = process.argv[2]
const { regionalOrders } = await import(pathToFileURL(resolve(runtime, "examples/regional-orders.mjs")))
const staticBin = resolve(runtime, "target/release/semiotic4-static")
const scatterBin = resolve(runtime, "target/release/semiotic4-scatter")
const names = []
const quote = text => {
  assert.match(text, /^[a-zA-Z]+$/)
  return JSON.stringify(text)
}
const integer = n => {
  assert.ok(Number.isSafeInteger(n))
  return String(n)
}
const list = (rows, format) => "[" + rows.map(format).join(", ") + "]"
const order = ({ id, region, day, amount }) =>
  "⟨" + [quote(id), quote(region), integer(day), integer(amount)].join(", ") + "⟩"

function read(chart, rows) {
  const scatter = chart === "scatter"
  const request = scatter
    ? { version: 3, plot, idType: "string", capacity: rows.length, commands: [{ op: "replace", expectedRevision: 0, rows }] }
    : { version: 4, plot, chart, rows }
  const out = JSON.parse(execFileSync(scatter ? scatterBin : staticBin,
    scatter ? ["evidence"] : ["semantics", "0", "100"], { input: JSON.stringify(request) }))
  const table = (out.semanticScene ?? out).table
  assert.equal(table.totalRows, rows.length)
  assert.equal(table.rows.length, rows.length)
  assert.ok(table.rows.every(row => row.shape && !row.missing.length))
  return table.rows
}

function theorem(name, statement) {
  names.push("``" + name)
  console.log("theorem " + name + " : " + statement + " := by decide")
}
console.log("import Publication\nimport AxiomPolicy\nopen Publication\nset_option maxRecDepth 4096")
for (const revision of [1, 2]) {
  const rows = regionalOrders(revision === 2, true).filter(row => row.amount !== null)
  assert.equal(new Set(rows.map(r => r.id)).size, rows.length)
  const keys = field => [...new Set(rows.map(r => r[field]))]
  const sum = rows => rows.reduce((n, row) => n + row.amount, 0)
  const points = read("scatter", rows.map(r => ({ id: r.id, category: r.region, x: r.day, y: r.amount })))
  const daily = read("line", keys("day").map(day => ({
    id: "day-" + day, x: day, y: sum(rows.filter(r => r.day === day))
  })))
  const bars = read("bar", keys("region").map(region => {
    const group = rows.filter(r => r.region === region)
    return { id: region, category: region, value: sum(group), barTrace: {
      revision, unit: "USD", aggregate: "sum", inputs: group.map(r => ({ sourceId: r.id, value: r.amount }))
    } }
  }))
  const stamp = "s" + revision, source = "rows" + revision, result = "result" + revision
  console.log('def ' + stamp + ' : Stamp := ⟨"orders", 1, ' + revision + '⟩')
  console.log("def " + source + " : List Order := " + list(rows, order))
  console.log("def " + result + " : Report := ⟨" + stamp + ", " + list(points, row =>
    order({ id: row.id, region: row.details.category, day: row.cells[0], amount: row.cells[1] })) + ",")
  // The renderer sorts the line. Canonicalize by first key occurrence in the ledger.
  console.log(list(keys("day"), day => {
    const row = daily.find(r => r.id === "day-" + day)
    return "(" + row.cells.map(integer).join(", ") + ")"
  }) + ",")
  console.log(list(bars, row => {
    const trace = row.details.barTrace
    assert.equal(trace.unit, "USD")
    assert.equal(trace.aggregate, "sum")
    assert.equal(row.id, row.cells[0])
    return "(" + [quote(row.id), integer(row.cells[1]), integer(trace.revision),
      list(trace.inputs, r => "(" + quote(r.sourceId) + ", " + integer(r.value) + ")")].join(", ") + ")"
  }) + "⟩")
  theorem("ledger" + revision, result + " = project " + stamp + " " + source)
}
theorem("correction", "publish result1 s2 rows2 (some result2) = result2")
theorem("delayed", "publish result2 s2 rows2 (some result1) = result2")
theorem("mixed", "publish result1 s2 rows2 (some { result2 with points := result1.points }) = result1")
theorem("wrongGeneration", "publish result1 s2 rows2 (some { result2 with stamp := { s2 with generation := 0 } }) = result1")
theorem("lostGift", 'publish result1 s2 rows2 (some { result2 with bars := result2.bars.map fun b => (b.1, b.2.1, b.2.2.1, b.2.2.2.filter (fun i => i.1 != "Gift")) }) = result1')
console.log("run_cmd auditGuarantees [" + names.join(", ") + "]")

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
  assert.match(text, /^[a-zA-Z0-9-]+$/)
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
console.log("import Attribution\nimport AxiomPolicy\nopen Publication Disclosure\nset_option maxRecDepth 4096")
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

  // Use two native inputs so the fractional means (-2.5 and -3.5) are
  // represented exactly in binary. Check the returned contributors as well.
  const pair = rows.filter(row => ["Gift", "Refund"].includes(row.id))
  assert.equal(pair.length, 2)
  const inputs = pair.map(row => ({ sourceId: row.id, value: row.amount }))
  const encode = entries => list(entries, r => "(" + quote(r.sourceId) + ", " + integer(r.value) + ")")
  const pairName = "pair" + revision
  console.log("def " + pairName + " : List Input := " + encode(inputs))
  const summary = (aggregate, value, contributors) => {
    const row = { id: "posted", category: "posted", value }
    if (contributors) row.barTrace = { revision, unit: "USD", aggregate, inputs: contributors }
    const [out] = read("bar", [row])
    const trace = out.details?.barTrace
    if (contributors) {
      assert.equal(trace.revision, revision)
      assert.equal(trace.aggregate, aggregate)
      assert.equal(trace.unit, "USD")
    } else assert.equal(trace, undefined)
    return { value: out.cells[1], entries: trace?.inputs ?? [] }
  }
  const count = summary("count", pair.length, inputs.map(r => ({ ...r, value: 1 })))
  const mean = summary("mean", sum(pair) / pair.length, inputs)
  const totals = summary("sum", sum(pair))
  theorem("count" + revision, encode(count.entries) + " = " + pairName + ".map (fun r => (r.1, (1 : Int))) ∧ net " +
    encode(count.entries) + " = " + integer(count.value))
  theorem("mean" + revision, encode(mean.entries) + " = " + pairName +
    " ∧ (disclose (fun _ => false) " + pairName + ").mean = some (" + integer(mean.value * 2) + ", 2)")
  theorem("totals" + revision, "(disclose (fun _ => false) " + pairName + ").visible = " + encode(totals.entries) +
    " ∧ net " + pairName + " = " + integer(totals.value))
  // This is a projection of a complete native trace. The native host does
  // not accept a truncated trace as evidence for a complete total.
  const partial = encode(mean.entries.filter(r => r.sourceId !== "Gift"))
  theorem("hiddenZero" + revision, '(disclose (fun id => id != "Gift") ' + pairName + ").visible = " + partial +
    " ∧ net " + partial + " = net " + pairName + " ∧ (" + partial + " : List Input).length < " + pairName + ".length")
}
theorem("correction", "publish result1 s2 rows2 (some result2) = result2")
theorem("delayed", "publish result2 s2 rows2 (some result1) = result2")
theorem("mixed", "publish result1 s2 rows2 (some { result2 with points := result1.points }) = result1")
theorem("wrongGeneration", "publish result1 s2 rows2 (some { result2 with stamp := { s2 with generation := 0 } }) = result1")
theorem("lostGift", 'publish result1 s2 rows2 (some { result2 with bars := result2.bars.map fun b => (b.1, b.2.1, b.2.2.1, b.2.2.2.filter (fun i => i.1 != "Gift")) }) = result1')
// Read the displayed totals from native bars and the two delta answers
// independently from the runtime's contributor-based explanation.
const { readingLedgers, deliveryCase } = await import(pathToFileURL(resolve(runtime, "examples/ledger-readings.mjs")))
const ledgers = readingLedgers()
const cases = [...ledgers, deliveryCase("B12", 22)]
const native = []
for (const { id, before, after, change } of cases) {
  assert.ok(["books", "orders"].includes(id))
  assert.equal(change.status, "answered")
  const values = [before, after].flatMap(snapshot => {
    const out = JSON.parse(execFileSync(staticBin, ["evidence"], { input: JSON.stringify(snapshot.chart) }))
    const rows = out.semanticScene.table.rows
    assert.equal(rows.length, 2)
    return [change.left, change.right].map(key => {
      const row = rows.find(r => r.id === key)
      assert.equal(row.cells[0], key)
      assert.ok(!row.missing.length && row.shape.kind === "rect")
      return integer(row.cells[1])
    })
  })
  const t = "(Margin.bars " + values.map(n => "(" + n + ")").join(" ") + ")"
  const [edit] = change.changes
  assert.equal(change.changes.length, 1)
  const ids = before.evidence.records.map(r => r.id).sort()
  assert.equal(new Set(ids).size, ids.length)
  function encodeLedger({ evidence }, index) {
    assert.deepEqual(evidence.records.map(r => r.id).sort(), ids)
    const sums = [0, 0]
    const branches = evidence.records.map(({ id, category, value, omission }) => {
      assert.ok([change.left, change.right].includes(category))
      if (omission) {
        assert.equal(omission, "missingValue")
        assert.equal(value, null)
      } else integer(value)
      const pair = [change.left, change.right].map((key, i) => {
        const n = category === key ? value ?? 0 : 0
        sums[i] += n
        return integer(n)
      })
      return "if k = " + quote(id) + " then (" + pair.join(", ") + ") else "
    })
    assert.deepEqual(sums.map(integer), values.slice(index, index + 2))
    return "(fun k => " + branches.join("") + "(0, 0))"
  }
  const alternate = native.length === ledgers.length
  theorem((alternate ? "alternate" : id) + "Identity", "Attribution.identify " + list(ids, quote) +
    " " + encodeLedger(before, 0) + " " + encodeLedger(after, 2) + " = some " + quote(edit.sourceId))
  native.push({ values: "([" + values.join(", ") + "] : List Int)", record: quote(edit.sourceId) })
  if (alternate) continue
  const [a, b, c, d] = values.map(n => "(" + n + " : Int)")
  theorem(id + "Margins", a + " - " + b + " = " + integer(change.before.margin) + " ∧ " +
    c + " - " + d + " = " + integer(change.after.margin))
  theorem(id + "Deltas", c + " - " + a + " = " + integer(edit.leftDelta) + " ∧ " +
    d + " - " + b + " = " + integer(edit.rightDelta))
  theorem(id + "Shift", "Margin.shift " + t + " = " + integer(change.shift))
  theorem(id + "Swing", "Margin.swing " + t + " = " + integer(Math.abs(change.shift)))
  theorem(id + "Record", "Margin.shift " + t + " = (" + integer(edit.leftDelta) + " : Int) - (" +
    integer(edit.rightDelta) + ") ∧ Margin.shift " + t + " = " + integer(edit.shift))
}
const [, books, alternate] = native
theorem("sameTotals", books.values + " = " + alternate.values + " ∧ " + books.record + " ≠ " + alternate.record)
console.log("run_cmd auditGuarantees [" + names.join(", ") + "]")

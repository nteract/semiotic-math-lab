// Check the shipping host's answers against a separate specification of the
// library ledger. No formula or exchange is supplied by the Lean model.
import assert from "node:assert/strict"
import { readFile, writeFile } from "node:fs/promises"
import { resolve } from "node:path"
import { pathToFileURL } from "node:url"

const [, , runtime, output] = process.argv
if (!runtime || !output) throw Error("Pass the experiment directory and an output .lean file")
const base = pathToFileURL(resolve(runtime) + "/")
const { loadContinuity, composeMarks } = await import(new URL("packages/static-host/dist/index.js", base))
const { compareReturns, ledger, redraw, recoverRoutes } = await import(new URL("examples/book-returns.mjs", base))
const engine = await WebAssembly.compile(await readFile(new URL("packages/static-host/dist/semiotic_static_wasm.wasm", base)))
const reader = await loadContinuity("books", engine)
const report = compareReturns(reader, ledger(composeMarks))
const routes = ["hh", "hr", "rh", "rr"], stacks = ["outH", "outR", "inH", "inR"]
const rows = {
  hh: [1,0,0,0], hr: [0,1,0,0], rh: [0,0,1,0], rr: [0,0,0,1],
  outH: [1,1,0,0], outR: [0,0,1,1], inH: [1,0,1,0], inR: [0,1,0,1],
  net: [0,1,-1,0], crossing: [0,1,1,0], balance: [0,1,-1,0], home: [1,0,0,0], counter: [0,1,1,0]
}
for (let x = 5; x <= 45; x++) {
  const marks = ledger(composeMarks, x)
  const amounts = [x,60-x,45-x,x-5]
  for (const [id, row] of Object.entries(rows))
    assert.equal(marks.get(id).value, row.reduce((v, k, i) => v + k * amounts[i], 0))
  assert.deepEqual(compareReturns(reader, marks), report)
  for (const id of ["home", "counter"]) {
    const printed = Object.fromEntries([...stacks,id].map(key => [key,marks.get(key).value]))
    const restored = redraw(composeMarks, report.choices[id].bridge, printed)
    assert.deepEqual(routes.map(key => restored.get(key).value), amounts)
  }
}
// A held-out interpretation of the same four roles, home bank to work bank.
const commute = { outH: 30, outR: 20, inH: 25, inR: 25, counter: 17 }
const travel = recoverRoutes(report.choices.counter.bridge, commute)
assert.deepEqual(travel, [19, 11, 6, 14])
const changes = new Map(report.forward.answers[1].exchange.map(e => [e.record, e.delta]))
const other = travel.map((v, i) => v + changes.get(routes[i]))
assert.ok(other.every(n => n >= 0))
for (const key of [...stacks, "counter"]) {
  const total = cells => cells.reduce((n, amount, i) => n + amount * rows[key][i], 0)
  assert.equal(total(travel), commute[key])
  assert.equal(total(other), key === "counter" ? 15 : commute[key])
}
function int(n) { assert.ok(Number.isSafeInteger(n)); return n < 0 ? "(" + n + ")" : String(n) }
function list(items) { return "[" + items.join(",") + "]" }
function vector(id) { assert.ok(Object.hasOwn(rows, id)); return list(rows[id].map(int)) }
const goals = [], proofs = []
function replay(answer, visible) {
  const view = list(visible.map(vector)), q = vector(answer.question)
  if (answer.status === "recoverable") {
    const terms = list(answer.terms.map(t => "(" + int(t.weight) + "," + vector(t.mark) + ")"))
    goals.push("Answers " + view + " [" + q + "]")
    proofs.push("transfer " + view + " " + q + " " + terms + " " + int(answer.divisor) +
      " (by decide) (by decide) (by decide)")
  } else {
    assert.equal(answer.status, "ambiguous")
    const changes = new Map(answer.exchange.map(({ record, delta }) => [record, delta]))
    assert.equal(changes.size, answer.exchange.length)
    for (const id of changes.keys()) assert.ok(routes.includes(id))
    const z = list(routes.map(key => int(changes.get(key) ?? 0)))
    goals.push("(¬ Answers " + view + " [" + q + "])")
    proofs.push("obstruction " + view + " [" + q + "] " + q + " " + z +
      " (by decide) (by unfold Silent; decide) (by decide)")
    goals.push("dot " + q + " " + z + " = " + int(answer.difference))
    proofs.push("by decide")
  }
}
function group(answers, questions, shown, statuses) {
  assert.deepEqual(answers.map(a => a.question), questions)
  assert.deepEqual(answers.map(a => a.status[0]).join(""), statuses)
  for (const a of answers) replay(a, shown)
}
group(report.forward.answers, ["net","crossing"], stacks, "ra")
group(report.reverse.answers, stacks, routes, "rrrr")
for (const id of ["home", "counter", "balance"]) {
  const trial = report.choices[id]
  group(trial.answers, routes, stacks, "aaaa")
  if (id === "balance") {
    assert.equal(trial.bridge, null)
    for (const a of trial.answers) replay(a, [...stacks,id])
  } else {
    assert.deepEqual(trial.bridge.annotations, [id])
    group(trial.bridge.answers, routes, [...stacks,id], "rrrr")
  }
}
await writeFile(output, "import Analogies\nopen Analogies\nset_option maxRecDepth 6000\n" +
  "theorem AnalogyReplay.checked :\n  " + goals.join(" ∧\n  ") + " :=\n  ⟨" + proofs.join(",\n  ") + "⟩\n")
console.log("Generated", goals.length, "Lean obligations from the packaged API, unchanged across 41 tables")

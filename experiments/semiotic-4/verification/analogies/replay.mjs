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
function replay(answer, visible, keys = routes) {
  const view = list(visible.map(vector)), q = vector(answer.question)
  if (answer.status === "recoverable") {
    // Two names can have equal incidence vectors. The recipe must use
    // the names actually disclosed to this reader as well as the right math.
    for (const { mark } of answer.terms) assert.ok(visible.includes(mark), "Unavailable formula term: " + mark)
    const terms = list(answer.terms.map(t => "(" + int(t.weight) + "," + vector(t.mark) + ")"))
    goals.push("Answers " + view + " [" + q + "]")
    proofs.push("transfer " + view + " " + q + " " + terms + " " + int(answer.divisor) +
      " (by decide) (by decide) (by decide)")
  } else {
    assert.equal(answer.status, "ambiguous")
    const changes = new Map(answer.exchange.map(({ record, delta }) => [record, delta]))
    assert.equal(changes.size, answer.exchange.length)
    for (const id of changes.keys()) assert.ok(keys.includes(id))
    const z = list(keys.map(key => int(changes.get(key) ?? 0)))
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
// Independent incidence vectors for the binary profile study. Recheck
// every successful decoding and a concrete failure after pinning only 1111.
const { compareProfiles } = await import(new URL("examples/binary-profiles.mjs", base))
for (const [n, order, adjacent, cost] of [[2,1,false,1],[3,2,true,2],[3,2,false,1],[4,2,false,5],[4,3,false,1]]) {
  const trial = compareProfiles(reader, composeMarks, n, order, adjacent)
  const ids = Array.from({ length: 2 ** n }, (_, i) => i.toString(2).padStart(n,"0"))
  for (const id of ids) {
    rows[id] = ids.map(key => Number(key === id))
    rows["all-" + id] = ids.map(key => Number([...id].every((v,i) => v === "0" || key[i] === "1")))
  }
  const expected = ids.filter(id => [...id].filter(v => v === "1").length <= order && !(adjacent && id === "101"))
  assert.deepEqual(trial.shown, expected.map(id => "all-" + id))
  const bridge = trial.result.bridge
  const offered = ids.filter(id => !expected.includes(id) && [...id].filter(bit => bit === "0").length <= 1)
  assert.deepEqual(trial.annotations, offered)
  assert.equal(bridge.annotations.length, cost)
  assert.equal(new Set(bridge.annotations).size, cost, "Repeated annotation")
  for (const id of bridge.annotations) assert.ok(trial.annotations.includes(id), "Unavailable annotation: " + id)
  assert.deepEqual(bridge.answers.map(a => a.question), ids)
  for (const a of bridge.answers) {
    assert.equal(a.status, "recoverable")
    replay(a,[...trial.shown, ...bridge.annotations],ids)
  }
  const a = trial.result.answers.find(a => a.status === "ambiguous")
  replay(a,trial.shown,ids)
  if (cost > 1) replay(trial.pinned.answers.find(a => a.status === "ambiguous"),[...trial.shown,ids.at(-1)],ids)
}
// Check both runtime endpoints at once against all possible triple
// amounts, including a case whose intermediate sum exceeds 2^53.
const { tripleWeightRange } = await import(new URL("packages/layout-feed/record-frame.mjs", base))
const m = Number.MAX_SAFE_INTEGER
for (const [n, ab, ac, bc] of [[8,4,3,2],[4,1,1,1],[0,0,0,0],[6,6,4,4],[m,m,m,m]]) {
  const { low, high } = tripleWeightRange(n, ab, ac, bc)
  goals.push("(∀ t : Nat, (∃ x y z slack : Nat, x+t = " + ab + " ∧ y+t = " + ac +
    " ∧ z+t = " + bc + " ∧ x+y+z+t+slack = " + n + ") ↔ " + int(low) + " ≤ t ∧ t ≤ " + int(high) + ")")
  proofs.push("(fun t => Metaphors.tripleWeight " + [n,ab,ac,bc].join(" ") + " t)")
}
await writeFile(output, "import Analogies\nimport Metaphors\nopen Analogies\nset_option maxRecDepth 6000\nset_option maxHeartbeats 5000000\n" +
  "theorem AnalogyReplay.checked :\n  " + goals.join(" ∧\n  ") + " :=\n  ⟨" + proofs.join(",\n  ") + "⟩\n")
console.log("Generated", goals.length, "Lean obligations for the ledger, binary profiles and triple weights")

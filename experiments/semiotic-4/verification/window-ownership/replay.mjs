// Compare the reported time, ID, count and sample range with a scan of every
// canonical interval. The oracle never divides a sample time by a hop.
import assert from "node:assert/strict"
import { execFileSync } from "node:child_process"
import { createHash } from "node:crypto"
import { readFileSync, writeFileSync } from "node:fs"

const [binary, wasmFile, output] = process.argv.slice(2)
assert.ok(
  binary && wasmFile && output,
  "Usage: node replay.mjs NATIVE WASM Replay.lean|--measure"
)
const measure = output === "--measure"
const module = await WebAssembly.compile(readFileSync(wasmFile))
const bits = new DataView(new ArrayBuffer(8))
function adjacent(x, direction) {
  if (x === 0) return direction * Number.MIN_VALUE
  bits.setFloat64(0, x)
  bits.setBigUint64(0, bits.getBigUint64(0) + BigInt(Math.sign(x) * direction))
  return bits.getFloat64(0)
}
function rank(x) {
  assert.ok(Number.isFinite(x))
  bits.setFloat64(0, Math.abs(x))
  return BigInt(Math.sign(x)) * bits.getBigUint64(0)
}
const cases = []
function add(name, hop, width, steps, center, events, retain = 80) {
  const rows = events.map((x, i) => ({ id: String(i), x, y: (i % 11) - 5 }))
  cases.push({ name, hop, width, steps, center, rows, retain })
}
add("tumbling loss", 0.1, 0.1, 1, 0, [0.6])
add("split identities", 0.1, 0.2, 2, 0, [0.6, 0.7, 0.8, 0.6])
for (const hop of [0.01, 0.05, 0.1, 0.2, 0.3, 0.7, 1.1, 8]) {
  for (const center of [
    0,
    Math.floor(1.7e12 / hop),
    -Math.floor(1.7e12 / hop)
  ]) {
    const events = []
    for (let i = -12; i <= 12; i++) {
      const edge = (center + i) * hop
      events.push(adjacent(edge, -1), edge, adjacent(edge, 1), edge)
    }
    // Reverse arrival order, then include a gap.
    events.reverse()
    events.push(null)
    for (const steps of [1, 3, 2.5]) {
      add(
        "grid",
        hop,
        hop * steps,
        Number.isInteger(steps) ? steps : null,
        center,
        events
      )
    }
  }
}
add("retention", 0.1, 0.25, null, 0, [-0.3, 0.2, 0.6, 0.8, 1.3, 0.6], 3)

function input(c, rows) {
  return {
    version: 4,
    chart: "line",
    plot: { width: 300, height: 160 },
    rows,
    aggregate: {
      window: c.steps === 1 ? "tumbling" : "hopping",
      size: c.width,
      stat: "count",
      retain: c.retain,
      ...(c.steps === 1 ? {} : { hop: c.hop })
    }
  }
}
function scan(c) {
  const result = []
  for (let k = c.center - 32; k <= c.center + 32; k++) {
    const start = k * c.hop
    const end = c.steps === null ? start + c.width : (k + c.steps) * c.hop
    const ys = c.rows
      .filter((r) => r.x !== null && start <= r.x && r.x < end)
      .map((r) => r.y)
    if (ys.length)
      result.push({
        start,
        end,
        count: ys.length,
        minimum: Math.min(...ys),
        maximum: Math.max(...ys)
      })
  }
  return result.slice(-c.retain)
}
function readings(page) {
  assert.equal(page.table.nextOffset, null, "fixture exceeded the page size")
  const ids = new Set()
  return page.table.rows.map((row) => {
    const { start, end, count, sampleRange } = row.details.window
    assert.ok(!ids.has(row.id), "duplicate source window ID")
    ids.add(row.id)
    assert.ok(
      row.id.startsWith("window:") && Number(row.id.slice(7)) === start,
      "window ID changed identity"
    )
    assert.equal(row.cells[1], count, "drawn count disagrees with evidence")
    return { start, end, count, ...sampleRange }
  })
}
function capture(c) {
  const api = new WebAssembly.Instance(module).exports
  const pushes = []
  const invoke = (fn, value) => {
    const bytes = Buffer.from(JSON.stringify(value))
    pushes.push(bytes)
    const ptr = api.static_input(bytes.length)
    new Uint8Array(api.memory.buffer, ptr, bytes.length).set(bytes)
    assert.equal(fn(0), 0)
  }
  invoke(api.static_open, input(c, []))
  for (let i = 0; i < c.rows.length; i += 11)
    invoke(api.static_push, c.rows.slice(i, i + 11))
  assert.equal(api.static_semantics(0, 0, 512), 0)
  const wasm = Buffer.from(
    new Uint8Array(
      api.memory.buffer,
      api.static_output_ptr(),
      api.static_output_len()
    )
  )
  const request = JSON.stringify(input(c, c.rows))
  const native = execFileSync(binary, ["semantics", "0", "512"], {
    input: request
  })
  return { request, pushes: Buffer.concat(pushes), native, wasm }
}
const mismatch = { native: 0, wasm: 0 }
let testedWindows = 0
let testedInputs = 0
const witnesses = []
const hashes = []
for (const c of cases) {
  const bytes = capture(c)
  const expected = scan(c)
  testedWindows += expected.length
  testedInputs += c.rows.filter((r) => r.x !== null && r.y !== null).length
  for (const engine of ["native", "wasm"]) {
    const actual = readings(JSON.parse(bytes[engine]))
    try {
      assert.deepEqual(actual, expected)
    } catch (e) {
      if (!measure)
        throw Error(
          c.name + ", " + engine + ", center " + c.center + ", hop " + c.hop,
          { cause: e }
        )
      mismatch[engine]++
    }
    if (!measure && cases.indexOf(c) < 2) {
      hashes.push(
        [
          engine,
          engine === "wasm" ? bytes.pushes : bytes.request,
          bytes[engine]
        ]
          .map((v, i) => (i ? createHash("sha256").update(v).digest("hex") : v))
          .join(" ")
      )
      const timestamps = "[" + c.rows.map((r) => rank(r.x)).join(",") + "]"
      for (const w of actual)
        witnesses.push(
          "countWindow (" +
            rank(w.start) +
            ") (" +
            rank(w.end) +
            ") " +
            timestamps +
            " = " +
            w.count
        )
    }
  }
}
if (!measure) {
  const proof = [
    "import WindowOwnership",
    "import AxiomPolicy",
    "open WindowOwnership",
    "namespace WindowReplay",
    ...hashes.map(
      (h) => "-- engine, concatenated input SHA-256, response SHA-256: " + h
    ),
    "theorem checked :\n  " + witnesses.join(" ∧\n  ") + " := by decide",
    "run_cmd auditGuarantees [``checked]",
    "end WindowReplay",
    ""
  ].join("\n")
  writeFileSync(output, proof)
}
console.log(
  JSON.stringify({
    cases: cases.length,
    admittedSamples: testedInputs,
    expectedWindows: testedWindows,
    mismatchedCases: mismatch
  })
)

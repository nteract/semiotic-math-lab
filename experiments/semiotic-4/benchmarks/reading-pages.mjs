// Run with a release semiotic_static_wasm.wasm. Each trial gets a fresh owner.
import assert from "node:assert/strict"
import { readFileSync } from "node:fs"
import { performance } from "node:perf_hooks"

const wasm = await WebAssembly.compile(readFileSync(process.argv[2]))
const encoder = new TextEncoder()
const decoder = new TextDecoder()
const median = xs => [...xs].sort((a, b) => a - b)[Math.floor(xs.length / 2)]
for (const count of [512, 4096]) {
  const source = encoder.encode(JSON.stringify({ version: 4, chart: "line", plot: { width: 640, height: 360 },
    rows: Array.from({ length: count }, (_, i) => ({ id: String(i), x: i, y: i % 7 === 0 ? null : (997 * i) % 257 })) }))
  const trials = []
  for (let trial = 0; trial < 7; trial++) {
    const { exports: api } = await WebAssembly.instantiate(wasm)
    const ptr = api.static_input(source.length)
    new Uint8Array(api.memory.buffer, ptr, source.length).set(source)
    assert.equal(api.static_open(0), 0)
    const before = api.memory.buffer.byteLength
    function read(offset) {
      assert.equal(api.static_semantics(0, offset, 1), 0)
      const text = decoder.decode(new Uint8Array(api.memory.buffer, api.static_output_ptr(), api.static_output_len()))
      assert.equal(JSON.parse(text).table.rows[0].rowIndex, offset)
    }
    const start = performance.now()
    read(0)
    const cold = performance.now() - start
    const after = api.memory.buffer.byteLength
    const warmStart = performance.now()
    for (let k = 1; k <= 64; k++) read((k * 997) % count)
    trials.push({ cold, warm: (performance.now() - warmStart) / 64, memoryGrowth: after - before })
  }
  console.log(JSON.stringify({ rows: count, trials: trials.length, warmPagesPerTrial: 64,
    medianColdMs: median(trials.map(t => t.cold)), medianWarmMs: median(trials.map(t => t.warm)),
    medianLinearMemoryGrowthBytes: median(trials.map(t => t.memoryGrowth)) }))
}

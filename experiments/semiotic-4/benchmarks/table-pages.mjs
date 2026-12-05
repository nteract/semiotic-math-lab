// Installed into the benchmark page by Playwright. Validate what a reader can
// reach in either a single table or a host with previous/next row controls.
export function installTableReader() {
  window.visitBenchmarkTable = (table, expected, visit) => {
    const next = Array.from(table.querySelectorAll("button")).find(button => button.textContent === "Next rows")
    let seen = 0
    do {
      const rows = table.tBodies[0].rows
      if (!rows.length && seen < expected) throw Error("Empty accessibility table page")
      for (const row of rows) {
        if (seen >= expected) throw Error("Extra accessible rows or a page that failed to advance")
        visit(row, seen++)
      }
      if (!next || next.disabled) break
      next.click()
    } while (true)
    if (seen !== expected) throw Error("Reached " + seen + " accessible rows, expected " + expected)
  }
}

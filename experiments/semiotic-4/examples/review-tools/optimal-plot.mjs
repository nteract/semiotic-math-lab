import { presentReview } from "./canvas.mjs"

export function inspectOptimalPlot() {
  const plot = document.getElementById("plot")
  const tip = document.getElementById("tip")
  const zoom = document.getElementById("zoom")
  let view, active, pointer

  function show(mark, point) {
    active = mark
    tip.hidden = !mark
    if (!mark) return
    tip.textContent = mark.dataset.info
    const box = point ?? mark.getBoundingClientRect()
    const x = point ? point.x : box.left + box.width / 2
    const y = point ? point.y : box.top + box.height / 2
    tip.style.left = Math.max(4, Math.min(innerWidth - tip.offsetWidth - 4, x + 10)) + "px"
    tip.style.top = Math.max(4, Math.min(innerHeight - tip.offsetHeight - 4, y + 10)) + "px"
  }
  function hide() {
    pointer = null
    show(null)
  }
  function readPointer(event) {
    if (view) return
    pointer = { x: event.clientX, y: event.clientY }
    show(event.target.closest(".mark"), pointer)
  }
  plot.addEventListener("pointermove", readPointer)
  plot.addEventListener("click", readPointer)
  plot.addEventListener("pointerleave", () => { if (!view && pointer) hide() })
  plot.addEventListener("focusin", event => {
    if (view) return
    pointer = null
    show(event.target.closest(".mark"))
  })
  plot.addEventListener("focusout", () => { if (!view) hide() })
  document.addEventListener("keydown", event => { if (event.key === "Escape") hide() })

  function refresh() {
    if (view) return view.refresh()
    if (!active) return
    const mark = pointer ? document.elementFromPoint(pointer.x, pointer.y)?.closest(".mark") : document.activeElement
    if (mark?.matches(".mark") && plot.contains(mark)) show(mark, pointer)
    else hide()
  }
  window.addEventListener("resize", refresh)
  window.addEventListener("scroll", refresh, true)
  function applyZoom() {
    const svg = plot.querySelector("svg")
    if (svg) svg.style.minWidth = zoom.value === "native" ? "0" : ""
    plot.style.width = zoom.value === "native" ? (svg?.viewBox.baseVal.width ?? 600) + "px" : zoom.value + "%"
    refresh()
  }
  zoom.onchange = applyZoom
  function present(root) {
    view?.dispose()
    view = undefined
    hide()
    plot.replaceChildren(...(root ? [root] : []))
    if (root) view = presentReview(root, { selector: ".mark", tooltip: tip, inspect: show })
  }
  return { present, applyZoom }
}

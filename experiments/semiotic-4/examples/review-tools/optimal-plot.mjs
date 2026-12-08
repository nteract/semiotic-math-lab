import { presentReview } from "./canvas.mjs";

export function presentOptimalPlot(plot, root) {
  plot.replaceChildren(root);
  const tip = document.getElementById("tip");
  const view = presentReview(root, {
    selector: ".mark",
    tooltip: tip,
    inspect(mark, point) {
      tip.hidden = !mark;
      if (!mark) return;
      tip.textContent = mark.dataset.info;
      tip.style.left = Math.max(4, Math.min(innerWidth - tip.offsetWidth - 4, point.x + 10)) + "px";
      tip.style.top = Math.max(4, Math.min(innerHeight - tip.offsetHeight - 4, point.y + 10)) + "px";
    },
  });
  if (view) plot.onpointermove = plot.onfocusin = null;
}

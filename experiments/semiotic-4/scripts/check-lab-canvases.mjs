import assert from "node:assert/strict";
import { resolve } from "node:path";
import { readFile } from "node:fs/promises";
import { pathToFileURL } from "node:url";
import { createRequire } from "node:module";

const [tool, file] = process.argv.slice(2);
const cases = {
  "physics-review": [{ root: "#after svg", mark: ".body-mark", tip: "#tip" }],
  "network-review": ["node", "edge"].map((kind) => ({
    root: "#after .plot svg",
    mark: '.network-mark[data-type="' + kind + '"]',
    tip: "#mark-tip",
  })),
  "process-optimality": [{ root: "#plot svg", mark: ".mark[data-type=edge]", tip: "#tip" }],
  "network-optimality": [{ root: "#plot svg", mark: ".mark[data-type=node]", tip: "#tip" }],
};
assert.ok(cases[tool] && file, "Pass a review tool and its packed HTML file");
const engine = process.env.REVIEW_BROWSER ?? "chromium";
const browser = await createRequire(import.meta.url)("playwright")[engine].launch();
try {
  const context = await browser.newContext({
    offline: true,
    viewport: { width: 1100, height: 900 },
    reducedMotion: "reduce",
  });
  const live = await context.newPage(),
    ref = await context.newPage(),
    errors = [];
  for (const p of [live, ref]) p.on("pageerror", (e) => errors.push(e.message));
  const base = pathToFileURL(resolve(file)),
    reference = new URL(base);
  reference.searchParams.set("renderer", "svg");
  for (const scenario of cases[tool]) {
    await Promise.all([live.goto(base.href), ref.goto(reference.href)]);
    for (const p of [live, ref]) {
      if (scenario.select) await p.locator(scenario.select).selectOption(scenario.value);
      if (scenario.button) await p.locator(scenario.button).click();
    }
    const plot = live.locator(scenario.root).first(),
      other = ref.locator(scenario.root).first();
    const canvas = plot.locator("canvas");
    await canvas.waitFor();
    assert.equal(await plot.locator(scenario.mark).count(), 0, "No per-mark DOM in the live view");
    assert.equal(await other.locator("canvas").count(), 0, "Reference keeps its own SVG geometry");
    await other.locator(scenario.mark).first().waitFor({ state: "attached" });
    const downloads = ref.locator("details").filter({ has: ref.getByText("Save SVG", { exact: true }) });
    await downloads.locator("summary").click();
    if (tool === "physics-review") {
      await ref.locator("#targets").check()
      await other.waitFor()
    }
    const downloadLabel = await other.evaluate(svg => "Download " + (svg.getAttribute("aria-label") || svg.querySelector("title")?.textContent || "Chart"))
    const [file] = await Promise.all([
      ref.waitForEvent("download"),
      downloads.getByRole("button", {name: downloadLabel, exact:true}).last().click(),
    ]);
    const saved = await readFile(await file.path(), "utf8");
    assert.match(saved, /<svg\b/);
    assert.doesNotMatch(saved, /<canvas\b/);
    if (tool === "physics-review") {
      assert.ok(await ref.evaluate(source => {
        const copy = new DOMParser().parseFromString(source, "image/svg+xml")
        const active = document.querySelector("#after svg")
        return copy.querySelectorAll("path,circle,line").length === active.querySelectorAll("path,circle,line").length &&
          copy.querySelector(".dot")?.style.vectorEffect === "non-scaling-stroke"
      }, saved), "the download includes the displayed targets and non-scaling outlines")
      await ref.locator("#targets").uncheck()
    }
    await downloads.locator("summary").click();
    for (const width of [1100, 650]) {
      await Promise.all([
        live.setViewportSize({ width, height: 900 }),
        ref.setViewportSize({ width, height: 900 }),
      ]);
      await other.scrollIntoViewIfNeeded();
      await canvas.scrollIntoViewIfNeeded();
      const target = await other.evaluate((root, selector) => {
        const view = root.viewBox.baseVal,
          inverse = root.getScreenCTM().inverse();
        const candidates = [...root.querySelectorAll(selector)];
        for (const mark of candidates) {
          const shape = mark.matches("rect,circle,path") ? mark : mark.querySelector("circle,rect,path");
          if (!shape) continue;
          const b = shape.getBoundingClientRect(),
            points = [[b.left + b.width / 2, b.top + b.height / 2]];
          if (shape.getTotalLength)
            for (const f of [0.5, 0.35, 0.65, 0.25, 0.75]) {
              const p = shape
                .getPointAtLength(shape.getTotalLength() * f)
                .matrixTransform(shape.getScreenCTM());
              points.push([p.x, p.y]);
            }
          for (const [x, y] of points) {
            if (document.elementFromPoint(x, y)?.closest(selector) !== mark) continue;
            const local = new DOMPoint(x, y).matrixTransform(shape.getScreenCTM().inverse());
            if (!shape.isPointInFill(local) && !shape.isPointInStroke(local)) continue;
            const point = new DOMPoint(x, y).matrixTransform(inverse);
            return { x, y, fx: (point.x - view.x) / view.width, fy: (point.y - view.y) / view.height };
          }
        }
      }, scenario.mark);
      assert.ok(target, tool + " reference has reachable " + scenario.mark);
      let pixel
      if (tool === "physics-review") {
        const { PNG } = createRequire(import.meta.url)("playwright-core/lib/utilsBundle")
        const raster = PNG.sync.read(await ref.screenshot({scale:"css"}))
        const offset = 4 * (Math.floor(target.y) * raster.width + Math.floor(target.x))
        pixel = [...raster.data.subarray(offset, offset+3)]
      }
      await ref.mouse.move(target.x, target.y);
      const tip = live.locator(scenario.tip),
        referenceTip = ref.locator(scenario.tip);
      await referenceTip.waitFor();
      const expected = await referenceTip.innerText();
      assert.ok(expected);
      const hit = await canvas.evaluate((c, p) => {
        const b = c.getBoundingClientRect();
        return {
          x: b.left + p.fx * b.width,
          y: b.top + p.fy * b.height,
          rgba: [...c
            .getContext("2d")
            .getImageData(Math.floor(p.fx * c.width), Math.floor(p.fy * c.height), 1, 1).data],
        };
      }, target);
      assert.ok(hit.rgba[3], tool + " paints the source geometry")
      if (pixel) {
        assert.ok(pixel.some((value,i) => Math.abs(value-[251,250,244][i]) > 32), "physics foreground differs from the board")
        assert.ok(pixel.every((value,i) => Math.abs(value-hit.rgba[i]) < 26),
          "Canvas body RGB " + hit.rgba + " matches reference " + pixel)
      }
      await live.mouse.move(hit.x, hit.y);
      await tip.waitFor({ timeout: 3000 }).catch(async (error) => {
        const surface = await live.evaluate(
          ({ x, y }) => document.elementFromPoint(x, y)?.outerHTML.slice(0, 80),
          hit,
        );
        throw new Error(
          [tool, scenario.value ?? scenario.mark, width, expected, surface, JSON.stringify(hit)].join(
            " / ",
          ),
          { cause: error },
        );
      });
      assert.equal(await tip.innerText(), expected, tool + " reads the same source");
      const b = await tip.boundingBox();
      assert.ok(
        Math.hypot(
          Math.max(0, b.x - hit.x, hit.x - b.x - b.width),
          Math.max(0, b.y - hit.y, hit.y - b.y - b.height),
        ) < 60,
      );
      await ref.bringToFront()
      await ref.mouse.move(target.x, target.y)
      const focusReference = () => ref.evaluate(({ x, y, selector }) => {
        const mark = document.elementFromPoint(x, y).closest(selector)
        document.activeElement?.blur()
        mark.focus({ preventScroll: true })
      }, { x: target.x, y: target.y, selector: scenario.mark })
      await focusReference()
      await ref.mouse.move(0, 0)
      assert.equal(await referenceTip.innerText(), expected)
      assert.ok(await referenceTip.isVisible(), tool + " SVG keyboard reading after pointer leave at " + width)
      await ref.mouse.move(target.x, target.y)
      await focusReference()
      await ref.mouse.down()
      await ref.mouse.up()
      assert.equal(await referenceTip.innerText(), expected)
      assert.ok(await referenceTip.isVisible())
      await ref.mouse.move(0, 0)
      await referenceTip.waitFor({ state: "hidden", timeout: 3000 })
      await ref.keyboard.press("Escape")
      await live.bringToFront()
      await live.mouse.move(hit.x, hit.y)
      await plot.focus()
      await plot.press("Home")
      const pinned = await tip.innerText()
      await live.mouse.move(0, 0)
      assert.equal(await tip.innerText(), pinned)
      assert.ok(await tip.isVisible(), tool + " Canvas keyboard reading after pointer leave at " + width)
      await live.mouse.move(hit.x, hit.y)
      await plot.press("Home")
      const selection = live.locator("#selection")
      const previous = await selection.count() ? await selection.textContent() : null
      await live.mouse.down()
      await live.mouse.up()
      if (previous !== null) {
        await live.waitForFunction(value => document.getElementById("selection").textContent !== value, previous)
      }
      assert.equal(await tip.innerText(), expected)
      await live.mouse.move(0, 0)
      await tip.waitFor({ state: "hidden", timeout: 3000 })
      await plot.press("Escape")
      await plot.focus();
      await plot.press("Home");
      await tip.waitFor();
      const first = await tip.innerText();
      await plot.press("ArrowRight");
      assert.notEqual(await tip.innerText(), first);
      if (tool === "physics-review" || tool === "network-review") {
        const reading = await tip.innerText()
        await live.evaluate(() => window.scrollBy(0, 12))
        await live.waitForFunction(({selector,reading}) => {
          const tip = document.querySelector(selector)
          return !tip.hidden && tip.textContent === reading
        }, {selector:scenario.tip,reading})
        await plot.press("Enter")
        assert.match(await live.locator("#selection").innerText(), /Selected/)
      }
      await plot.press("Escape");
      await tip.waitFor({ state: "hidden" });
      if (tool === "physics-review" || tool === "network-review")
        assert.equal(await live.locator("#selection").innerText(), "")
    }
  }
  if (tool === "physics-review") {
    await live.locator("#motion").click()
    await live.locator("#play").click()
    const plot = live.locator("#after [data-review-canvas]")
    await plot.press("Home")
    assert.equal(await live.locator("#play").getAttribute("aria-pressed"), "false")
    const tick = await live.locator("#tick").inputValue()
    await live.waitForTimeout(250)
    assert.equal(await live.locator("#tick").inputValue(), tick)
    await live.locator("#chart").selectOption("GaltonBoardChart")
    await live.locator("#example").selectOption("galton-sample")
    await live.locator("#sample-reading summary").click()
    const gallery = JSON.parse(await live.locator("#embedded-gallery").textContent())
    const balls = gallery.cases.find(c => c.id === "galton-sample").sample.balls
    for (const ball of balls) {
      const path = live.locator("#sample-rows tr").filter({has:live.getByRole("rowheader",{name:ball.id,exact:true})})
      assert.ok(await path.locator("canvas").evaluate((canvas, turns) => {
        const ctx = canvas.getContext("2d"), n = turns.length, scale = Math.min(48 / (2*n+2), 30 / (n+2))
        let x = 0
        return turns.every((right, i) => {
          const next = x + (right ? 1 : -1)
          const px = Math.floor((24 + (x + next) * scale / 2) * canvas.width / 48)
          const py = Math.floor(((30 - n * scale) / 2 + (i + .5)*scale) * canvas.height / 30)
          x = next
          return ctx.getImageData(px,py,1,1).data[3] > 0
        })
      }, ball.turns), ball.id + " paints each seeded turn")
    }
  }
  assert.deepEqual(errors, []);
  console.log(
    engine +
      " verified " +
      tool +
      " Canvas paint, pointer identity, keyboard reading and resize against its SVG reference",
  );
} finally {
  await browser.close();
}

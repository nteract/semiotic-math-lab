"""Check pixel-space witnesses for signed stack offsets and world-copy placement."""
import json
from fractions import Fraction
from math import isclose
import subprocess
import sys

WIDTH, HEIGHT = 240, 160


def solve(chart, data):
    request = {"plot": {"width": WIDTH, "height": HEIGHT}, "chart": chart, "data": data}
    result = subprocess.run([sys.argv[1]], input=json.dumps(request), capture_output=True,
                            check=True, text=True)
    return json.loads(result.stdout)["marks"]


def at_x(mark, x):
    return sorted(p[1] for p in mark["points"] if isclose(p[0], x, abs_tol=1e-8))


def stack(a, b, pos, neg):
    # Signed prefix and suffix values are constant while one middle layer crosses.
    names = ["positive", "negative", "crossing", "top", "bottom"]
    rows = [{"id": name, "values": [pos, -neg, value, 3, -4]}
            for name, value in [("left", a), ("right", -b)]]
    marks = solve("stacked-area", {"series": names, "rows": rows})
    x = WIDTH * Fraction(a, a + b)
    low, high = -neg - b - 4, pos + a + 3

    def y(value):
        return HEIGHT * Fraction(high - value, high - low)

    for layer, interval in [("top", [pos, pos + 3]), ("bottom", [-neg - 4, -neg])]:
        [mark] = [m for m in marks if m["key"] == [layer]]
        observed = at_x(mark, x)
        expected = sorted(map(y, interval))
        assert len(observed) == 2 and all(isclose(v, w, abs_tol=1e-8)
                                          for v, w in zip(observed, expected)), (layer, observed, expected)
    parts = [m for m in marks if m["key"][0] == "crossing"]
    assert len(parts) == 2 and parts[0]["key"] != parts[1]["key"]
    for mark, offset in zip(parts, [pos, -neg]):
        tip = at_x(mark, x)
        assert len(tip) == 2 and all(isclose(v, y(offset), abs_tol=1e-8) for v in tip)


def region(start, west):
    outer = [[-170, -10], [0, -10], [170, -10], [170, 10], [0, 10], [-170, 10]]
    ring = outer[start:] + outer[:start]
    hole = [[west, -2], [west, 2], [west + 10, 2], [west + 10, -2], [west, -2]]
    [mark] = solve("choropleth", [{"id": "region", "value": 1, "rings": [ring + [ring[0]], hole]}])
    _, retained = mark["rings"]
    xs = [p[0] for p in retained]

    def projected(lon):
        return WIDTH / 2 + HEIGHT * lon / 360

    assert isclose(min(xs), projected(west)) and isclose(max(xs), projected(west + 10))


for a, b in [(1, 1), (3, 7), (11, 2)]:
    for pos, neg in [(0, 0), (5, 9), (9, 5)]:
        stack(a, b, pos, neg)
for start in range(6):
    for west in [-160, 150]:
        region(start, west)
print("Checked 9 signed-stack frames and 12 rotated longitude fixtures")

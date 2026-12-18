#!/usr/bin/env python3
"""Independent stateless RFC 002 replay for check-treemap-adaptive.mts JSONL.

Reconstruct the proposal schedule, boxes and prices from the request. The
windmill oracle solves the quadratic at 90 decimal digits, without bisection.
This is finite executable evidence, with no Lean or perceptual claim.
"""
import argparse
from decimal import Decimal, localcontext
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
import json
import math
from pathlib import Path
import sys

G, Q = 2**44, 2**36
DEFAULTS = dict(keepGroupsTogether=25, leaveRoom=50, keepOrder=10, balanceShapes=65)


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def near(x):
    return math.floor(x + F(1, 2))


def edge(a, b, share):
    return a + near((b-a)*share)


def windmill(box, masses, witness):
    a, b, c, d, e = masses
    total = sum(masses)
    low = math.ceil(F(Q*(total-b-c), total))
    high = math.floor(Q*(1-F(b, total-c)))
    # Expanded polynomial, in the integer numerator k.
    A = -total*(a+b+e)
    B = Q*(total*(total-c-b) + a*(total-c) - d*(total-b))
    C = -Q*Q*a*(total-c-b)

    def p(k):
        return A*k*k + B*k + C

    witness["bracket"] = [low, high, p(low), p(high)]
    require(low < high and p(low) >= 0 >= p(high), "bracket")
    with localcontext() as ctx:
        ctx.prec = 90
        root = (-B - Decimal(B*B-4*A*C).sqrt()) / (2*A)
        k = min(range(math.floor(root), math.ceil(root)+1), key=lambda j: (abs(p(j)), j))
    require(low <= k <= high, "root outside bracket")
    witness["k"] = k
    x = F(k, Q)
    left, top, bottom = d*x/(total*x-a), a/(total*x), b/(total*(1-x))
    x0, y0, x1, y1 = box
    l, r = [edge(x0, x1, z) for z in (left, x)]
    t, u = [edge(y0, y1, z) for z in (top, bottom)]
    # With extreme weights the quantized root can invert the center.
    # Reject the proposal before trying to tile or validate its children.
    require(x0 < l < r < x1 and y0 < t < u < y1, "invalid grid extent")
    return [(x0,y0,r,t), (r,y0,x1,u), (l,u,x1,y1), (x0,t,l,y1), (l,t,r,u)]


def partition(weights, ratio):
    """Exact rational costs. A tuple records the complete best prefix."""
    n, total = len(weights), sum(weights)

    def cost(row):
        scale = ratio*total/sum(row)**2
        return max(scale*max(row), 1/(scale*min(row)))

    if len(set(weights)) == 1:
        def balanced(k):
            small, extra = divmod(n, k)
            return [small+1]*extra + [small]*(k-extra)
        return min((balanced(k) for k in range(1,n+1)),
                   key=lambda lengths: max(cost(weights[:m]) for m in set(lengths)))
    best = [(F(1), [])]
    for end in range(1, n+1):
        options = [(max(best[i][0], cost(weights[i:end])), best[i][1]+[end-i])
                   for i in reversed(range(end))]
        best.append(min(options, key=lambda pair: pair[0]))
    return best[-1][1]


class Tree:
    def __init__(self, request):
        self.nodes = request["nodes"]
        self.ids = [node["id"] for node in self.nodes]
        require(len(self.ids) == len(set(self.ids)) and 1 <= len(self.ids) <= 64, "identity")
        self.indices = list(range(len(self.ids)))
        self.children = [[] for _ in self.ids]
        roots = []
        for i, node in enumerate(self.nodes):
            if "parent" in node:
                self.children[self.ids.index(node["parent"])].append(i)
                require(node["parent"] != node["id"], "cycle")
            else:
                roots.append(i)
        require(len(roots) == 1, "root")
        self.root = roots[0]
        self.bfs = [self.root]
        for i in self.bfs:
            self.bfs.extend(self.children[i])
        require(len(self.bfs) == len(self.ids), "disconnected tree")
        self.values = [node.get("value", 1) for node in self.nodes]
        for i in reversed(self.bfs):
            if self.children[i]:
                require("value" not in self.nodes[i], "branch value")
                self.values[i] = self.mass(self.children[i])
            else:
                require(type(self.values[i]) is int and 1 <= self.values[i] <= 10**6, "leaf value")
        self.cfg = request["tiling"]
        self.plot = self.cfg.get("viewport", {"width":600, "height":400})
        self.w, self.h = self.plot["width"], self.plot["height"]
        require(all(type(v) is int and 1 <= v <= 4096 for v in (self.w,self.h)), "viewport")

    def mass(self, ids):
        return sum(self.values[i] for i in ids)

    def physical(self, box):
        x,y,r,b = box
        return F(94*self.w*(r-x),100*G), F(91*self.h*(b-y),100*G)

    def orders(self):
        ids = self.indices
        adjacent = [set(ch) for ch in self.children]
        for i in ids:
            for child in self.children[i]:
                adjacent[child].add(i)
        group = lambda i: self.nodes[i].get("group", "")
        degree = lambda i: -len(adjacent[i])
        connected = sorted(ids, key=degree)
        route = []
        while len(route) < len(ids):
            route.append(min((i for i in connected if i not in route),
                             key=lambda i: bool(route and i not in adjacent[route[-1]])))
        seen = []
        for name, order in [
            ("Authored order",ids), ("Group neighbors",sorted(ids,key=group)),
            ("Group and connection strength",sorted(ids,key=lambda i:(group(i), degree(i)))),
            ("Most connected first",connected), ("Follow strong connections",route),
            ("Largest values first",sorted(ids,key=lambda i:-self.values[i])),
            ("Reverse authored order",ids[::-1])
        ]:
            if order not in seen:
                seen.append(order)
                yield "Binary: "+name, order, None

    def schedule(self):
        free = self.cfg.get("order","free") == "free"
        if free:
            yield from self.orders()
        yield "Horizontal strips", self.indices, None
        yield "Vertical strips", self.indices, None
        if not free:
            return
        left = self.cfg.get("searchBudget",16)
        parents = [i for i in self.bfs if len(self.children[i]) >= 5]
        for rank in self.indices:
            for parent in parents:
                centers = sorted(self.children[parent],key=self.values.__getitem__)
                if rank < len(centers):
                    center = centers[rank]
                    for shift in range(4):
                        if left == 0:
                            return
                        left -= 1
                        yield f"Windmill {parent}/{center}/{shift}", self.indices, (parent,center,shift)

    def build(self, name, order, local, witness):
        cells, traversal = {}, []

        def cuts(ids, box):
            if len(ids) == 1:
                visit(ids[0],box)
                return
            value = self.mass(ids)
            split = min(range(1,len(ids)), key=lambda i: abs(value-2*self.mass(ids[:i])))
            fraction = F(self.mass(ids[:split]),value)
            x,y,r,b = box
            width,height = self.physical(box)
            if width >= height:
                mid = edge(x,r,fraction)
                halves = (x,y,mid,b), (mid,y,r,b)
            else:
                mid = edge(y,b,fraction)
                halves = (x,y,r,mid), (x,mid,r,b)
            cuts(ids[:split],halves[0])
            cuts(ids[split:],halves[1])

        def visit(i, box):
            cells[i] = box
            traversal.append(i)
            ids = sorted(self.children[i], key=order.index)
            if not ids:
                return
            if local and local[0] == i:
                _, center, shift = local
                ids.remove(center)
                ends = [0]
                for j in range(1,4):
                    ends.append(min(range(ends[-1]+1,len(ids)-3+j),
                                    key=lambda p: abs(4*self.mass(ids[:p])-j*self.mass(ids))))
                ends.append(len(ids))
                runs = [ids[a:b] for a,b in zip(ends,ends[1:])]
                runs = runs[shift:]+runs[:shift]+[[center]]
                witness["arms"] = runs
                regions = windmill(box, [self.mass(run) for run in runs], witness)
                for run, region in zip(runs, regions):
                    cuts(run,region)
            elif name.endswith("strips"):
                vertical = name.startswith("Vertical")
                def orient(rect):
                    x,y,r,b = rect
                    return (y,x,b,r) if vertical else rect
                x,y,r,b = orient(box)
                w,h = self.physical(box)
                lengths = partition([self.values[j] for j in ids],h/w if vertical else w/h)
                witness.setdefault("strips", {})[str(i)] = lengths
                start, top = 0,y
                for size in lengths:
                    run = ids[start:start+size]
                    start += size
                    bottom = edge(y,b,F(self.mass(ids[:start]),self.mass(ids)))
                    left = x
                    for k, child in enumerate(run):
                        right = edge(x,r,F(self.mass(run[:k+1]),self.mass(run)))
                        visit(child,orient((left,top,right,bottom)))
                        left = right
                    top = bottom
            else:
                cuts(ids,box)

        visit(self.root,(0,0,G,G))
        witness.update(order=traversal, grid=[cells[i] for i in self.indices])
        for i,(x,y,r,b) in cells.items():
            require(x < r and y < b, "invalid grid extent")
            area = (r-x)*(b-y)
            total, mass = self.values[self.root], self.values[i]
            error = abs(total*area-mass*G**2)
            require(error <= min(total*G**2//10**9,mass*G**2//10**5), "root share error")
            if self.children[i]:
                children = [cells[j] for j in self.children[i]]
                require(sum((c-a)*(d-b0) for a,b0,c,d in children) == area, "coverage")
                require(all(x<=l<rr<=r and y<=t<bb<=b for l,t,rr,bb in children), "containment")
                for (l,t,rr,bb),(u,v,s,z) in combinations(children,2):
                    require(rr<=u or s<=l or bb<=v or z<=t, "overlap")
        return cells, traversal

    def metrics(self, cells, order):
        excess, deficit, distance, inversions = 0,0,0,0
        centers = {}
        for i, (x,y,r,b) in cells.items():
            w,h = self.physical(cells[i])
            if not self.children[i]:
                excess += near(10**6*(max(w/h,h/w)-1))
                deficit += near(10**6*max(0,18-min(w,h)))
            inversions += sum(order.index(a)>order.index(b) for a,b in combinations(self.children[i],2))
            centers[i] = (near(F((6*G+94*(x+r))*self.w*1024,200*G)),
                          near(F((9*G+91*(y+b))*self.h*1024,200*G)))
        for i,j in combinations(self.indices,2):
            if "group" in self.nodes[i] and self.nodes[i]["group"] == self.nodes[j].get("group"):
                squared = sum((a-b)**2 for a,b in zip(centers[i],centers[j]))
                distance += (math.isqrt(4*squared)+1)//2
        return dict(leaveRoom=near(F(deficit,10**6)), balanceShapes=near(F(excess,10000)),
                    keepGroupsTogether=near(F(distance,1024)), keepOrder=inversions)

    def scene(self, candidate, cells, order):
        scene = candidate["scene"]
        require((scene["width"],scene["height"]) == (600,400) and not scene["edges"], "frame")
        require(candidate["order"] == [self.ids[i] for i in order], "traversal")
        require(len(scene["nodes"]) == len(order), "node count")
        worst, deficit, smallest = 1,0,None
        for node,i in zip(scene["nodes"],order):
            source = self.nodes[i]
            require(node["id"] == source["id"] and node["shape"] == "rect" and
                    node.get("parent") == source.get("parent") and node.get("group") == source.get("group")
                    and node["label"] == source.get("label",source["id"]) and
                    node["value"] == self.values[i], "node identity or mass")
            x,y,r,b = cells[i]
            l,t,w,h = 18+564*x/G,18+364*y/G,564*(r-x)/G,364*(b-y)/G
            for field,value in zip(("left","top","width","height","x","y"), (l,t,w,h,l+w/2,t+h/2)):
                tolerance = 0.000501 if field in ("x","y") else 1e-9
                require(math.isfinite(node[field]) and abs(node[field]-value) <= tolerance, "scene "+field)
            require(node["width"]>0 and node["height"]>0, "empty node")
            if not self.children[i]:
                w,h = node["width"]*self.w/600, node["height"]*self.h/400
                worst = max(worst,w/h,h/w)
                deficit += max(0,18-min(w,h))
                smallest = min(smallest or (math.inf,), (self.values[i], i, min(w,h)))
        return dict(worst=worst, deficit=deficit, smallSide=smallest[2])


def goal_choices(q):
    choices = {"separation":"leaveRoom", "sequences":"keepOrder"}
    if len(q["nodes"]) > 1:
        choices.update(parts="balanceShapes", measurements="balanceShapes")
    if any("group" in n for n in q["nodes"]):
        choices["groups"] = "keepGroupsTogether"
    return choices


def weights(q):
    if "goals" in q:
        def price(x):
            return int(x)*100 if isinstance(x,bool) else x
        return {g:price(q["goals"].get(g,0)) for g in DEFAULTS}
    choices = goal_choices(q)
    selected = {}
    intent = q.get("intent",{})
    require(not intent.get("purpose"), "pilot oracle accepts explicit priorities only")
    for priority in intent.get("priorities",[]):
        if priority in choices:
            selected.setdefault(choices[priority],100 >> len(selected))
    if not selected:
        return DEFAULTS
    return {g:selected.get(g,max(1,(100 >> len(selected))*v//65)) for g,v in DEFAULTS.items()}


def rank(rows, prices):
    ranges = {g:[min(row[g] for row in rows),max(row[g] for row in rows)] for g in prices}
    scores = [sum(prices[g]*((row[g]-lo)*10000//(hi-lo))
                  for g,(lo,hi) in ranges.items() if hi>lo) for row in rows]
    winner = min(range(len(rows)),key=lambda i: (scores[i], [rows[i][g] for g in DEFAULTS if prices[g]], i))
    return dict(selected=winner,weights=prices,ranges=ranges,scores=scores)


def verify(q, report):
    tree = Tree(q)
    info = report["tilingReport"]
    require(info["claim"] == "best-compared" and info["version"] == 1, "claim")
    require(info["plot"] == tree.plot and info["sourceOrder"] == tree.ids, "plot or source")
    policy = dict(mode="adaptive",order="free",continuity="off",searchBudget=16,viewport=tree.plot)
    policy.update(tree.cfg)
    require(info["policy"] == policy and policy["continuity"] == "off", "policy")
    pool, seen, rejected, trace, outcomes, kinds = [], set(), [], [], [], []
    spent = 0
    for name, order, local in tree.schedule():
        step = dict(name=name)
        trace.append(step)
        spent += int(local is not None)
        try:
            cells, traversal = tree.build(name,order,local,step)
            key = tuple(cells[i] for i in tree.indices), tuple(traversal)
            require(key not in seen, "duplicate")
            seen.add(key)
        except ValueError as error:
            if str(error) not in ("duplicate","bracket","root share error","invalid grid extent"):
                raise
            step["refused"] = str(error)
            rejected.append(dict(plan=name,reason=str(error)))
            continue
        require(len(pool) < len(report["candidates"]), "missing candidate")
        row = report["candidates"][len(pool)]
        require(row["name"] == name, "proposal schedule")
        costs = tree.metrics(cells,traversal)
        require(row["metrics"] == costs, "metrics")
        step["costs"] = costs
        pool.append(costs)
        kinds.append("windmill" if local else "strips" if name.endswith("strips") else "binary")
        outcomes.append(tree.scene(row,cells,traversal))
    require(len(pool) == info["accepted"] == len(report["candidates"]) and len(trace) == info["attempted"]
            and rejected == info["rejections"] and spent == info["budgetUsed"], "work accounting")
    require(info["planTypes"] == kinds and info["fallback"] == (spent>0 and "windmill" not in kinds), "plan types")
    ranking = rank(pool,weights(q))
    require(report["ranking"] == ranking, "ranking")
    selected = ranking["selected"]
    require(info["selectedCosts"] == pool[selected] and info["referenceCosts"] == pool[0]
            and info["planType"] == kinds[selected] and info["referencePlan"] == report["candidates"][0]["name"]
            and info["selectedPlan"] == report["candidates"][selected]["name"], "selection")
    require(("intent" in q) == ("intent" in report), "intent receipt")
    aims = report.get("intent",{}).get("aims",[])
    require([aim["aim"] for aim in aims] == q.get("intent",{}).get("priorities",[]), "aim order")
    for aim in aims:
        g = goal_choices(q)[aim["aim"]]
        status = "overridden" if "goals" in q else "set"
        require(aim["from"] == "stated" and aim["status"] == status, "aim status")
        require(aim["levers"] == [dict(setting="goals."+g, value=ranking["weights"][g])], "lever")
        lo, hi = ranking["ranges"][g]
        value = pool[selected][g]
        require(aim["measures"] == [dict(measure=g, best=lo, worst=hi, value=value)], "receipt")
        require(aim["outcome"] == ("best" if value == lo else "traded"), "aim outcome")
    return dict(trace=trace, ranking=ranking, outcome=outcomes[selected], plan=info["selectedPlan"])


def replay(line):
    q, report = json.loads(line["request"]), json.loads(line["output"])
    require(sha256(line["output"].encode()).hexdigest() == line["sha256"], "output digest")
    witness = verify(q,report)
    result = witness["outcome"]
    require(abs(result["worst"]-1-line["gap"]) < 1e-7 and
            abs(result["deficit"]-line["deficit"]) < 1e-7, "post-fit measurement")
    witness.update(requestSha256=sha256(line["request"].encode()).hexdigest(), outputSha256=line["sha256"])
    return witness


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witnesses",type=Path)
    args = parser.parse_args()
    cases = [replay(json.loads(line)) for line in sys.stdin]
    require(cases, "empty input")
    for case in cases:
        result, ranking = case["outcome"], case["ranking"]
        price = ranking["scores"][ranking["selected"]]
        print(f'{case["plan"]}: {len(ranking["scores"])} plans, score {price}, '
              f'smallest leaf short side {result["smallSide"]:.2f} px, worst aspect {result["worst"]:.2f}')
    if args.witnesses:
        args.witnesses.write_text("".join(json.dumps(case,sort_keys=True)+"\n" for case in cases))

#!/usr/bin/env python3
"""Run on check-treemap-adaptive.mts JSONL. Alter one assertion at a time."""
import copy
import json
import sys

sys.dont_write_bytecode = True
from check_treemap_adaptive import replay, require, verify


def mutate(data, path, replacement):
    for field in path[:-1]:
        data = data[field]
    data[path[-1]] = replacement


def check(lines):
    require(len(lines) == 16, "incomplete pilot corpus")
    pair, inverted = [], []
    for row in lines:
        request, report = json.loads(row["request"]), json.loads(row["output"])
        values = [node.get("value") for node in request["nodes"]]
        if (values == [None, 110, 92, 70, 41, 1] and "goals" not in request
                and request["tiling"].get("searchBudget") == 4):
            pair.append((request, report, replay(row)))
        if values == [None, 1, 999997, 1, 1000000, 332]:
            replay(row)
            inverted.append(report["tilingReport"]["rejections"][0])
    require(inverted == [dict(plan="Windmill 0/1/0", reason="invalid grid extent")],
            "missing inverted center regression")
    require(len(pair)==2, "missing priority pair")
    (_,_,a), (request,report,b) = pair
    require(a["trace"] == b["trace"] and len(a["trace"]) == 8, "different pools")
    require([a["ranking"]["selected"],b["ranking"]["selected"]] == [2,5], "wrong winners")
    require(a["ranking"]["scores"][2]==140450 and b["ranking"]["scores"][5]==259000, "wrong scores")
    cells = ["candidates",5,"scene","nodes"]
    cases = [
        (cells+[1,"left"],77,"scene left"),
        (cells+[1,"x"],77,"scene x"),
        (cells+[5,"id"],"forged","node identity"),
        (cells+[5,"value"],2,"node identity"),
        (cells+[3,"parent"],"parks","node identity"),
        (["candidates",2,"scene","nodes",1,"width"],12,"scene width"),
        (["candidates",5,"order",1],"parks","traversal"),
        (["candidates",0,"metrics","leaveRoom"],0,"metrics"),
        (["ranking","ranges","leaveRoom"],[0,1],"ranking"),
        (["ranking","weights","keepOrder"],100,"ranking"),
        (["ranking","selected"],7,"ranking"),
        (["intent","aims"],[],"aim order"),
        (["intent","aims",0,"outcome"],"traded","aim outcome"),
        (["intent","aims",0,"measures"],[],"receipt"),
        (["intent","aims",1,"levers"],[],"lever"),
        (["tilingReport","claim"],"optimal","claim"),
        (["candidates"],report["candidates"][:5]+report["candidates"][6:],"proposal schedule"),
        (["candidates"],report["candidates"][:-1],"missing candidate"),
        (["tilingReport","budgetUsed"],5,"work accounting"),
    ]
    for path, value, reason in cases:
        altered = copy.deepcopy(report)
        mutate(altered,path,value)
        try:
            verify(request,altered)
        except ValueError as error:
            require(reason in str(error),f"{path} rejected for wrong reason: {error}")
        else:
            raise AssertionError(f"accepted forged {path}")
    for path, value, reason in [(["gap"],1.0,"post-fit"),(["sha256"],"00","output digest")]:
        altered = copy.deepcopy(lines[0])
        mutate(altered,path,value)
        try:
            replay(altered)
        except ValueError as error:
            require(reason in str(error),f"{path} rejected for wrong reason")
        else:
            raise AssertionError(f"accepted forged {path}")
    print(f"Checked eight proposals, both winners and {len(cases)+2} rejected mutations.")


if __name__ == "__main__":
    check([json.loads(line) for line in sys.stdin])

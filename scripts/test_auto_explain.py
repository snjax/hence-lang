"""Check the Auto proposal against the normal compile path and the DSL."""
from copy import deepcopy
import json

import auto_explain
from backend import auto
from verify_auto import ROOT, run


def main():
    names = ("FixedUnits", "Grant", "Allocation", "branches/Reservoir", "LoanBook",
             "WideBid", "curves/ExactOut", "ShareLedger")
    files = [str(ROOT / "examples/auto" / (name + ".hence")) for name in names]
    run(ROOT, "build", "Hence.IR.Auto.Export")
    raw = run(ROOT, "env", "lean", "--run", "scripts/Auto.lean", *files)
    examples = dict(zip(names, map(json.loads, raw.splitlines()), strict=True))
    reports = {}
    for name, data in examples.items():
        before = deepcopy(data)
        pinned = auto_explain.auto_parameter.reserve(data, None) if "constructor" in data else None
        ordinary = auto.compile_ast(data, pinned=pinned)
        observer = auto_explain.Report()
        observed = auto.compile_ast(data, pinned=pinned, explain=observer)
        assert ordinary == observed, name
        reports[name] = "\n".join(observer.render(data, observed))
        assert reports[name] == auto_explain.describe(data)
        assert before == data, name
        assert "pending verification" in reports[name]
        assert "No fallback or receive" in reports[name]
    transfer = reports["FixedUnits"].split("0xa9059cbb transfer(address,uint256) -> bool")[1]
    assert "May write units[msg.sender], units[$1]" in transfer
    assert transfer.count("InsufficientBalance($2)") == 1
    assert "When      msg.sender == $1\n    Unchanged units[msg.sender]" in transfer
    assert transfer.count("Emit      Transfer(msg.sender, $1, $2)") == 2
    assert "constructor(address,address)" in reports["Grant"]
    assert "Require  $1 != $2" in reports["Grant"]
    assert "Init     points[$2] = 60" in reports["Grant"]
    assert "Derived   fees = 10000 - (free + reserved)" in reports["Allocation"]
    assert "When      stored < $1\n    No further effects" in reports["branches/Reservoir"]
    assert "each owner, owed[owner] * 3 <= locked[owner] * 2" in reports["LoanBook"]
    assert "Implicit  $1 <= cash" in reports["LoanBook"]
    assert "quote((uint256,uint256),(uint256,uint256))" in reports["WideBid"]
    assert "uint512($1, $2) <= uint512($3, $4)" in reports["WideBid"]
    assert "reject nonzero high word on uint256 return" in reports["WideBid"]
    assert "512-bit product" in reports["curves/ExactOut"]
    assert "Implicit" in reports["ShareLedger"]
    bad = deepcopy(examples["Allocation"])
    bad["ast"]["contract"]["invariants"] = []
    try:
        auto_explain.describe(bad)
    except ValueError as e:
        assert "allocate (0x172cfa4c)" in str(e) and "fees" in str(e), e
    else:
        raise AssertionError("an unconstrained update was explained as a valid plan")
    print(f"Checked {len(names)} Auto plans, identical images and a missing equation")


if __name__ == "__main__":
    main()

"""PATH="$PWD/.work/bench:$PATH" python3 -B scripts/test_atomic_receipts.py [--compact]

Mutate one receipt at a time. Check the report envelope in Python and run
the generated rows through the same Lean checker as verify_atomic_factory.
"""
import argparse
from copy import deepcopy
from unittest import TestCase

import lake_build
import verify_atomic_factory as verifier
from test_atomic_factory import ROOT, build, chain, check


def controls(report, files, boot, code):
    txs = report["calls"]
    retry = txs["retry"]
    for path, value in [
        (("first",), report["factory"]),
        (("calls", "warmBoth", "tx", "accessList"), []),
        (("calls", "warmToken", "tx", "accessList", 0, "storageKeys", 0), "0x01"),
        (("calls", "warmToken", "tx", "accessList", 0, "address"), "0x" + "02" * 21),
        (("calls", "warmToken", "tx", "accessList", 0, "storageKeys"), [True]),
        (("calls", "warmToken", "tx", "accessList", 0), {"storageKeys": []}),
        (("creationBytes",), len(boot) + 1),
        (("runtimeBytes",), len(code) - 1),
        (("calls", "retry", "frame"), retry["frame"] - 1),
        (("calls", "retry", "frameUsed"), retry["frameUsed"] + 1),
        (("calls", "retry", "children", 0, "op"), "CREATE2"),
        (("calls", "setupOOG", "children", 1, "error"), "execution reverted"),
    ]:
        changed = deepcopy(report)
        target = changed
        for key in path[:-1]:
            target = target[key]
        target[path[-1]] = value
        with TestCase().assertRaises(ValueError, msg=path):
            verifier.records(changed, boot, code)

    expected, _ = verifier.request(files, boot, code, report)
    sender = verifier.quantity(report["sender"], 160)
    address = verifier.quantity(report["factory"], 160)
    guards = [expected, f"""
namespace FormalEVM.Request
open IR.Auto.AtomicFactory
def accepts := checked net {sender} boot
def retry : Row := {verifier.row(retry, address)}
#guard accepts records
"""]

    # Preserve the intrinsic fee, lengths and every reported field. A different
    # key changes the child's SLOAD charge, invalidating the measured history.
    for label in ("warmToken", "warmFactory", "warmBothOOG", "warmDuplicates", "warmRegistry"):
        changed = deepcopy(txs[label])
        for entry in changed["tx"]["accessList"]:
            entry["storageKeys"] = ["0x" + "ff" * 32 for _ in entry["storageKeys"]]
        index = list(txs).index(label)
        altered = verifier.row(changed, address)
        guards.append(f"#guard !(accepts (records.set {index} {altered}))")

    # Each failed parent can be retried from the same initial state. A
    # successful installation is mandatory, even in these shorter controls.
    for label in ("retry", "createOOG", "setupOOG", "parentOOG"):
        original = txs[label]
        suffix = "" if original["success"] else ", retry"

        def probe(row, valid=False):
            rendered = verifier.row(row, address)
            guards.append(f"#guard accepts [{rendered}{suffix}] == {verifier.flag(valid)}")

        probe(original, True)
        for index, child in enumerate(original["children"]):
            for name in ("gas", "used", "error"):
                changed = deepcopy(original)
                value = child[name]
                if name == "error":
                    value = "out of gas" if value is None else None
                else:
                    value += 1
                changed["children"][index][name] = value
                probe(changed)
            if child["error"] == "out of gas":
                # Preserve gas == used. The actual forwarding budget must still match.
                changed = deepcopy(original)
                changed["children"][index]["gas"] += 1
                changed["children"][index]["used"] += 1
                probe(changed)
        probe(dict(original, children=[]))
        if len(original["children"]) == 2:
            probe(dict(original, children=original["children"][:1]))
    guards.append("end FormalEVM.Request")
    lake_build.run(ROOT, "env", "lean", "--trust=0", "--stdin", input="\n".join(guards),
                   text=True, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--compact", action="store_true")
    args = parser.parse_args()
    with chain.anvil() as node:
        report = check(node, compact=args.compact)
    lake_build.build(*verifier.MODULES)
    files = verifier.emit(ROOT / "examples/historical")
    controls(report, files, *build(next(verifier.market.images(files)), compact=args.compact))

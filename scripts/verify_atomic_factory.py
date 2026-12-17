"""Check the selected Market factory images and a concrete Cancun history.

The deployment and dispatch theorems are universal. End-to-end creation
and registration are checked on the supplied rows, including failed calls.
JSON row labels are descriptive only. Validate redundant frame charges,
image lengths and first address against the data bound into the theorem.
"""
import argparse
import json
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

import auto_trust
import auto_entry
import gas_meter
import lake_build
import verify
import verify_market as market

ROOT = verify.ROOT
sys.path.insert(0, str(ROOT))
MODULES = ("FormalEVM.IR.Auto.AtomicFactory", "FormalEVM.Market.Delivery",
           "FormalEVM.IR.Auto.FactoryRun", "FormalEVM.DSL.Json")


def quantity(n, bits=64):
    if isinstance(n, str) and re.fullmatch("0x[0-9a-fA-F]+", n):
        n = int(n, 16)
    if type(n) is not int or not 0 <= n < 1 << bits:
        raise ValueError("invalid unsigned quantity")
    return str(n)


def flag(x):
    if type(x) is not bool:
        raise ValueError("expected boolean receipt status")
    return str(x).lower()


def payload(x):
    if not isinstance(x, str) or not re.fullmatch("0x(?:[0-9a-fA-F]{2})*", x):
        raise ValueError("expected hexadecimal bytes")
    return list(bytes.fromhex(x[2:]))


def fields(data, expected, *, optional=()):
    if not isinstance(data, dict) or data.keys() - set(optional) != set(expected.split()):
        raise ValueError(f"expected fields {expected}")


def child(c, op):
    fields(c, "op gas used error")
    if c["op"] != op or c["error"] not in (None, "out of gas"):
        raise ValueError(f"unexpected {op} receipt")
    return f'(some ⟨{quantity(c["gas"])}, {quantity(c["used"])}, {flag(c["error"] is None)}⟩)'


def row(r, factory):
    fields(r, "tx output success used frame frameUsed children")
    tx = r["tx"]
    fields(tx, "from to gas data", optional=("value",))
    if quantity(tx["to"], 160) != factory:
        raise ValueError("unexpected request target")
    data = payload(tx["data"])
    base = gas_meter.intrinsic(bytes(data))
    gas, used = quantity(tx["gas"]), quantity(r["used"])
    if (int(gas) != base + int(quantity(r["frame"])) or
            int(used) != base + int(quantity(r["frameUsed"]))):
        raise ValueError("incorrect frame gas")
    calls = r["children"]
    if not isinstance(calls, list) or len(calls) > 2:
        raise ValueError("unexpected children")
    created = child(calls[0], "CREATE") if calls else "none"
    setup = child(calls[1], "CALL") if len(calls) == 2 else "none"
    return (f'⟨{quantity(tx["from"], 160)}, {quantity(tx.get("value", 0), 256)}, '
            f'{data}, {gas}, {used}, {flag(r["success"])}, {payload(r["output"])}, {created}, {setup}⟩')


def records(report, boot, code):
    fields(report, "sender factory creationBytes runtimeBytes deploy calls first")
    if quantity(report["creationBytes"]) != str(len(boot)) or quantity(report["runtimeBytes"]) != str(len(code)):
        raise ValueError("incorrect factory image lengths")
    if not isinstance(report["calls"], dict):
        raise ValueError("expected calls by label")
    factory = quantity(report["factory"], 160)
    calls = report["calls"].values()
    rows = ",\n  ".join(row(r, factory) for r in calls)
    first = next((r for r in calls if r["success"] and r["children"]), None)
    if first is None or bytes(payload(first["output"])) != int(quantity(report["first"], 160)).to_bytes(32, "big"):
        raise ValueError("incorrect first installed address")
    return rows


def request(files, boot, code, report):
    sites, entry = auto_entry.factory(code, 0x06f2bf62, 0x1648f38e)
    pc, paid = sites["lookup"]
    lookup_base = paid + auto_entry.read_fee(code, pc)
    get, make = ('⟨%d,%d⟩' % sites[k] for k in ('lookup', 'create'))
    sender = quantity(report["sender"], 160)
    factory = quantity(report["factory"], 160)
    rows = records(report, boot, code)
    expected = "".join(f"import {m}\n" for m in MODULES) + f"""
namespace FormalEVM.Request
open IR.Auto.AtomicFactory
set_option maxRecDepth 160000
set_option maxHeartbeats 80000000
{market.literals(files)}
{market.literal("initFactory", "EVM.Bytes", boot)}
{market.literal("codeFactory", "EVM.Bytes", code)}
def net : Network := ⟨.market,{factory},codeFactory,body,0,3*2^159⟩
def records : List Row := [
  {rows}]
def Required : Prop :=
  Market.Delivery shares base actions boot body ∧
  Deployment initFactory codeFactory ∧
  Installation boot body ∧
  IR.Auto.FactoryEntry.Dispatch net.cfg codeFactory {get} {make} ∧
  IR.Auto.FactoryEntry.Rejects net.cfg codeFactory ∧
  IR.Auto.FactoryEntry.Lookup net.cfg codeFactory {lookup_base} ∧
  IR.Auto.FactoryEntry.Duplicate net.cfg codeFactory {sites["create"][1] + 18} ∧
  IR.Auto.FactoryEntry.ToCreate net.cfg codeFactory boot body {make} ∧
  IR.Auto.FactoryRun.Creates net.cfg codeFactory boot body {make} ∧
  EVM.Deployment.run initFactory {sender} net.factory.val 0 1000000 [] =
    .created codeFactory (EVM.Deployment.initial net.factory.val []) {quantity(report["deploy"])} ∧
  checked net {sender} boot records = true

#eval IO.println ("ABI " ++ (DSL.abiJson {{functions := [net.cfg.lookupABI,net.cfg.createABI]}}).compress)
end FormalEVM.Request
"""
    binding = """import Expected
namespace FormalEVM.Request
open IR.Auto.AtomicFactory
set_option maxRecDepth 160000
set_option maxHeartbeats 80000000
""" + entry + """
theorem delivered : Required :=
  by
    have parent : IR.Auto.CreateBoot.checked initFactory codeFactory = true := by native_decide
    have child : Proof.Inventory.Boot.checked IR.Auto.CreateBoot.emptyPlan
      IR.Auto.CreateBoot.noSlot boot body = true := by native_decide
    have guardOK : IR.Auto.GuardSlot.check codeFactory CREATE_PC = true := by native_decide
    have toCreate := dispatch.toCreate (boot := boot) (rt := body) guardOK (by native_decide) child
    exact ⟨Market.delivery,IR.Auto.CreateBoot.deploy parent,install child,
      dispatch,dispatch.rejects,dispatch.lookup (by native_decide) (by native_decide),
      dispatch.duplicate guardOK,toCreate,
      IR.Auto.FactoryRun.creates toCreate (by native_decide) (by native_decide),
      IR.Auto.CreateBoot.deploy_zero parent _ _ (by native_decide) (by decide),by native_decide⟩
#print axioms delivered
end FormalEVM.Request
"""
    return expected, binding.replace("CREATE_PC", str(sites["create"][0]))


def certify(files, boot, code, report, out):
    auto_trust.check_output(out, "native")
    expected, binding = request(files, boot, code, report)
    proof = expected + binding.removeprefix("import Expected\n")
    with TemporaryDirectory(dir=ROOT / ".work") as tmp:
        audit = auto_trust.check({"Certificate.lean": "import Expected\n"}, Path(tmp),
                                 expected, binding, "native", ("Request",))
    auto_trust.publish(out, proof, audit)
    return audit


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("history", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--trust", required=True, choices=["native"])
    parser.add_argument("--compact", action="store_true")
    parser.add_argument("--source", type=Path, default=ROOT / "examples/historical")
    args = parser.parse_args()
    report = json.loads(market.bounded(args.history, 1_000_000), object_pairs_hook=verify.unique)
    lake_build.build(*MODULES)
    files = market.emit(args.source)
    from backend.atomic_factory import build
    boot, code = build(next(market.images(files)), compact=args.compact)
    certify(files, boot, code, report, args.out)
    print("Verified deployment, dispatch, rejection, lookup, duplicates, creation paths through CALL and registration, and",
          len(report["calls"]), "concrete transactions")


if __name__ == "__main__":
    main()

"""Check the selected Market factory images and a concrete Cancun history.

The deployment and dispatch theorems are universal. End-to-end creation
and registration are checked on the supplied rows, including failed calls.
"""
import argparse
import json
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

import auto_trust
import auto_entry
import lake_build
import verify
import verify_market as market

ROOT = verify.ROOT
sys.path.insert(0, str(ROOT))
MODULES = ("FormalEVM.IR.Auto.AtomicFactory", "FormalEVM.Market.Delivery",
           "FormalEVM.IR.Auto.FactoryEntry", "FormalEVM.DSL.Json")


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


def row(r, factory):
    tx = r["tx"]
    if quantity(tx["to"], 160) != factory or tx.keys() - {"from", "to", "value", "gas", "data"}:
        raise ValueError("unexpected request target or fields")
    setup = "none"
    calls = r["children"]
    if [x["op"] for x in calls] not in ([], ["CREATE"], ["CREATE", "CALL"]):
        raise ValueError("unexpected children")
    if len(calls) == 2:
        c = calls[-1]
        setup = f'(some ⟨{quantity(c["gas"])}, {quantity(c["used"])}, {flag(c["error"] is None)}⟩)'
    return (f'⟨{quantity(tx["from"], 160)}, {quantity(tx.get("value", 0), 256)}, '
            f'{payload(tx["data"])}, {quantity(tx["gas"])}, {quantity(r["used"])}, '
            f'{flag(r["success"])}, {payload(r["output"])}, {setup}⟩')


def request(files, boot, code, report):
    sites, entry = auto_entry.factory(code, 0x06f2bf62, 0x1648f38e)
    pc, paid = sites["lookup"]
    lookup_base = paid + auto_entry.read_fee(code, pc)
    get, make = ('⟨%d,%d⟩' % sites[k] for k in ('lookup', 'create'))
    sender = quantity(report["sender"], 160)
    factory = quantity(report["factory"], 160)
    rows = ",\n  ".join(row(r, factory) for r in report["calls"].values())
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
    exact ⟨Market.delivery,IR.Auto.CreateBoot.deploy parent,install (by native_decide),
      dispatch,dispatch.rejects,dispatch.lookup (by native_decide) (by native_decide),
      IR.Auto.CreateBoot.deploy_zero parent _ _ (by native_decide) (by decide),by native_decide⟩
#print axioms delivered
end FormalEVM.Request
"""
    return expected, binding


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
    print("Verified factory deployment, universal dispatch, rejection and lookup, and",
          len(report["calls"]), "concrete transactions")


if __name__ == "__main__":
    main()

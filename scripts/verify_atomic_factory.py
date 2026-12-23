"""Check the selected Market factory images and a concrete Cancun history.

The deployment and dispatch theorems are universal. End-to-end creation
and registration are checked on the supplied rows, including failed calls.
JSON row labels are descriptive only. Validate redundant frame charges,
image lengths and first address against the data bound into the theorem.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import sys
import subprocess
from tempfile import TemporaryDirectory
from textwrap import indent

import auto_trust
import auto_entry
import gas_meter
import factory_requests
import protocol_cover as coverage
import lake_build
import verify
import verify_market as market

ROOT = verify.ROOT
sys.path.insert(0, str(ROOT))
SOURCE = "Factory.hence"
SOURCES = (*market.SOURCES, SOURCE)
SCHEMA = ("Hence.DSL.AtomicFactorySource", "Hence.DSL.Exchange.Source",
          "Hence.IR.FactoryABI", "Hence.Exchange.Factory", "Hence.DSL.Json")
MODULES = (*SCHEMA, "Hence.IR.Auto.AtomicFactory", market.MODEL, market.STATIC,
           "Hence.Market.FactoryHistory", "Hence.DSL.Service.Json")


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
    fields(tx, "from to gas data", optional=("value", "accessList"))
    if quantity(tx["to"], 160) != factory:
        raise ValueError("unexpected request target")
    data = payload(tx["data"])
    access = gas_meter.access_list(tx.get("accessList", []))
    base = gas_meter.intrinsic(bytes(data)) + gas_meter.access_fee(access)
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
            f'{data}, {gas}, {used}, {flag(r["success"])}, {payload(r["output"])}, {created}, {setup}, {access}⟩')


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


def declaration(files):
    return market.literal("factorySource", "List Nat", files[SOURCE]) + """
def declared := (DSL.AtomicFactorySource.parseLinked factorySource DSL.Exchange.contract).toOption
"""


def schema(files):
    """Planner only. Recheck parsing and both sides of the link in Required."""
    query = "".join(f"import {m}\n" for m in SCHEMA)
    query += "open Hence\nset_option maxRecDepth 160000\n" + declaration(files) + """
#eval show IO Unit from do
  let .ok cfg := DSL.AtomicFactorySource.parseLinked factorySource DSL.Exchange.contract
    | throw (IO.userError "Invalid Factory.hence or Exchange setup ABI")
  unless cfg.lookupABI == Exchange.Factory.signature do
    throw (IO.userError "Exchange requires getExchange(address)")
  unless IR.FactoryABI.valid cfg do throw (IO.userError "Invalid factory ABI or selector collision")
  IO.println ("NAMES " ++ (Lean.toJson [cfg.lookup,cfg.create,cfg.setup]).compress)
  IO.println ("IDS " ++ (Lean.toJson [IR.FactoryABI.selector cfg.lookupABI,
    IR.FactoryABI.selector cfg.createABI]).compress)
"""
    lake_build.build(*SCHEMA, stdout=subprocess.DEVNULL)
    result = lake_build.run(ROOT, "env", "lean", "--trust=0", "--stdin",
                            input=query, text=True, capture_output=True)
    if result.returncode:
        raise ValueError((result.stdout + result.stderr).strip())
    names, = [json.loads(s[6:]) for s in result.stdout.splitlines() if s.startswith("NAMES ")]
    ids, = [json.loads(s[4:]) for s in result.stdout.splitlines() if s.startswith("IDS ")]
    if any(not re.fullmatch("[A-Za-z_][A-Za-z_0-9]{0,254}", n) for n in names):
        raise ValueError("Invalid factory identifier")
    return dict(zip(("lookup", "create", "setup"), names, strict=True)), tuple(map(int, ids))


def request(files, boot, code, report=None, *, plan=None, selected=None, cover=False):
    names, ids = plan or schema(files)
    cfg = "⟨" + ",".join(json.dumps(name) for name in names.values()) + "⟩"
    sites, entry = auto_entry.factory(code, *ids)
    pc, paid = sites["lookup"]
    lookup_base = paid + auto_entry.read_fee(code, pc)
    get, make = ('⟨%d,%d⟩' % sites[k] for k in ('lookup', 'create'))
    factory, rows, history, concrete = "0", "", "", ""
    extra, chosen, diagnostics = (), "", ""
    if (report is not None and selected is not None) or (cover and selected is None):
        raise ValueError("choose --requests alone for a factory journal and --cover")
    if selected is not None:
        extra = factory_requests.MODULES
        _, factory, chosen, _ = selected
        args = f"initFactory ⟨net.cfg,codeFactory,boot,body,{make},net.factory⟩ chosen"
        history = f" ∧\n  Market.FactoryHistory.Selected {args}"
        concrete = f""",
      Market.FactoryHistory.selected {args}
        support (by native_decide)"""
        diagnostics = factory_requests.diagnostics(make)
        if cover:
            history += f" ∧\n  Market.FactoryHistory.Covered {args}"
            concrete += ",by unfold Market.FactoryHistory.Covered; native_decide"
            chosen += f"def entryCoverage := Market.FactoryHistory.inspect {args}\n"
            diagnostics += coverage.REPORT
    if report is not None:
        rows = records(report, boot, code)
        sender = quantity(report["sender"], 160)
        factory = quantity(report["factory"], 160)
        history = f""" ∧
  EVM.Deployment.run initFactory {sender} net.factory.val 0 1000000 [] =
    .created codeFactory (EVM.Deployment.initial net.factory.val []) {quantity(report["deploy"])} ∧
  checked net {sender} boot records = true"""
        concrete = """,
      IR.Auto.CreateBoot.deploy_zero parent _ _ (by native_decide) (by decide),by native_decide"""
    expected = "".join(f"import {m}\n" for m in (*MODULES, *extra)) + f"""
namespace Hence.Request
open IR.Auto.AtomicFactory
set_option maxRecDepth 160000
set_option maxHeartbeats 80000000
{market.literals(files)}
{declaration(files)}
{market.literal("initFactory", "EVM.Bytes", boot)}
{market.literal("codeFactory", "EVM.Bytes", code)}
def net : Network := ⟨{cfg},{factory},codeFactory,body,0,3*2^159⟩
def records : List Row := [
  {rows}]{chosen}
def Required : Prop :=
  declared = some net.cfg ∧
  net.cfg.lookupABI = Exchange.Factory.signature ∧
  Market.ModelDelivery shares base actions boot body ∧
  Deployment initFactory codeFactory ∧
  Installation boot body ∧
  IR.Auto.FactoryEntry.Dispatch net.cfg codeFactory {get} {make} ∧
  IR.Auto.FactoryEntry.Rejects net.cfg codeFactory ∧
  IR.Auto.FactoryEntry.Lookup net.cfg codeFactory {lookup_base} ∧
  IR.Auto.FactoryEntry.Duplicate net.cfg codeFactory {sites["create"][1] + 18} ∧
  IR.Auto.FactoryEntry.ToCreate net.cfg codeFactory boot body {make} ∧
  IR.Auto.FactoryRun.AllCreates net.cfg codeFactory boot body {make} ∧
  Registry.Setup.Adapter.Creates net.cfg codeFactory boot {make} ∧
  IR.Auto.FactoryLink.Refines net.cfg codeFactory boot body {make} ∧
  Market.FactoryHistory.Supports initFactory net.cfg codeFactory boot body {make} ∧
  Market.FactoryHistory.SupportsStart initFactory net.cfg codeFactory boot body {make} ∧
  {market.TAIL}{history}

#eval IO.println ("ABI " ++ (Lean.Json.mkObj [
  ("factory", DSL.abiJson {{functions := [net.cfg.lookupABI,net.cfg.createABI]}}),
  ("exchange", DSL.Exchange.Full.program.abiJson)]).compress)
end Hence.Request
"""
    binding = """import Expected
namespace Hence.Request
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
    have copied : IR.Auto.CopyInit.checked codeFactory
        (IR.Auto.GuardSlot.after codeFactory CREATE_PC) boot = true := by native_decide
    have toCreate := dispatch.toCreate guardOK copied child
    have tailOK : IR.Auto.FactoryRun.checked net.cfg codeFactory boot
        (IR.Auto.FactoryRun.tailPC codeFactory MAKE_SITE) = true := by native_decide
    have notEmpty : codeFactory ≠ [] := by native_decide
    have creates := IR.Auto.FactoryRun.creates toCreate tailOK notEmpty
    have allCreates := IR.Auto.FactoryRun.allCreates toCreate copied tailOK creates
    have service : Market.ModelDelivery shares base actions boot body := MODEL_PROOF
STATIC_PROOF
    have link := IR.Auto.FactoryLink.refines allCreates Registry.setupSelector notEmpty
    have support := Market.FactoryHistory.supports (boot := initFactory) service.certified link
    exact ⟨by native_decide,rfl,service,IR.Auto.CreateBoot.deploy parent,install child,
      dispatch,dispatch.rejects,dispatch.lookup (by native_decide) (by native_decide),
      dispatch.duplicate guardOK,toCreate,
      allCreates,Registry.Setup.Adapter.creates creates Registry.setupSelector,
      link,support,Market.FactoryHistory.supportsStart service.certified link,tailsCONCRETE⟩
#print axioms delivered
end Hence.Request
"""
    if diagnostics:
        binding = binding.replace("theorem delivered", diagnostics + "theorem delivered")
    binding = binding.replace("CREATE_PC", str(sites["create"][0])).replace("MAKE_SITE", make)
    binding = binding.replace("STATIC_PROOF", indent(market.static_proof(True), "  ").rstrip())
    return expected, binding.replace("MODEL_PROOF", market.MODEL_PROOF).replace("CONCRETE", concrete)


def replay(files, boot, code, report=None, *, plan=None, selected=None, cover=False, summary=None):
    expected, binding = request(files, boot, code, report, plan=plan, selected=selected, cover=cover)
    proof = expected + binding.removeprefix("import Expected\n")
    instrumented, audit = auto_trust.instrument(binding, "native", ("Request",))
    profile = "market-factory-history" if report is not None else "market-factory"
    if selected is not None:
        profile += "-requests-cover" if cover else "-requests"

    if summary is None:
        summary = {}

    def collect(output):
        chosen = selected[3]
        summary["replay"] = dict(selected=dict(chosen, execution=factory_requests.execution(
            output, chosen["requests"])))
        if not cover:
            return
        summary["coverage"] = coverage.report(output)
        summary["coverage"]["inputAudit"] = dict(
            theorem="Market.FactoryHistory.Selected", source="selected",
            participants="Market.Replay.Book.fromAddresses", check="Market.FactoryHistory.admitsInputs")

    try:
        verify.WORK.mkdir(exist_ok=True)
        with TemporaryDirectory(dir=verify.WORK) as tmp, coverage.diagnostics(cover):
            abi = verify.replay({"Certificate.lean": "import Expected\n"}, Path(tmp),
                                expected, instrumented, trust_audit=audit, inventory=profile,
                                diagnostics=collect if selected is not None else None)
    except SystemExit as exc:
        if selected is not None and factory_requests.MARKER in str(exc).splitlines():
            raise ValueError("factory input audit failed") from exc
        raise
    auto_trust.bind_proof(proof, audit.report)
    return proof, audit.report, json.loads(abi)


def certify(files, boot, code, report, out):
    auto_trust.check_output(out, "native")
    proof, audit, _ = replay(files, boot, code, report)
    auto_trust.publish(out, proof, audit)
    return audit


def encoded(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def scope(selected, cover):
    result = "Market.ModelDelivery+AtomicFactory.AllCreates+FactoryHistory.Supports"
    if selected:
        result += "+FactoryHistory.Selected" + ("+FactoryHistory.Covered" if cover else "")
    return result


def package(source, folder, create, *, history=None, requests=None, cover=False):
    """Rebuild the obligation from frozen sources and both supplied pairs of images.

    The package certificate is evidence to compare, never input to Lean.
    A history or request file is pinned by the caller independently of the package.
    """
    report = json.loads(history, object_pairs_hook=verify.unique) if history is not None else None
    if history is not None and not isinstance(report, dict):
        raise ValueError("Expected a factory history object")
    artifacts = market.read(source, SOURCES)
    plan = None
    summary = {}
    if history is not None and requests is not None:
        raise ValueError("choose either --history or --requests")
    selected = factory_requests.parse(requests) if requests is not None else None
    if selected is not None:
        artifacts["requests.json"] = selected[0]
    if history is not None:
        artifacts["history.json"] = history
    if create:
        from backend.atomic_factory import build
        files = dict(artifacts)
        market.compile_images(files, export=True, equivalent=True)
        plan = schema(files)
        boot, code = build(next(market.images(files)), compact=True, **plan[0])
        for name, image in zip(market.IMAGES, (boot, code), strict=True):
            artifacts[name] = f"0x{image.hex()}\n".encode()
        for name in market.IMAGES:
            artifacts["exchange." + name] = files[name]
    else:
        names = {*artifacts, *market.IMAGES, *("exchange." + k for k in market.IMAGES),
                 "abi.json", "exchange.abi.json", "Certificate.lean", "Certificate.lean.trust.json"}
        if {p.name for p in folder.iterdir()} != names:
            raise ValueError("Unexpected factory package contents")
        snapshot = {k: market.bounded(folder / k, 8_000_000 if k.startswith("Certificate.") else
                                       4 * 1024 * 1024 if k == "requests.json" else 1_000_000)
                    for k in names}
        for name, data in artifacts.items():
            if data != snapshot[name]:
                raise ValueError(f"Different factory input {name}")
        files = dict(artifacts)
        for name in market.IMAGES:
            artifacts[name] = snapshot[name]
            files[name] = artifacts["exchange." + name] = snapshot["exchange." + name]
        boot, code = market.images(artifacts)
    _, body = market.images(files)
    lake_build.build(*MODULES, *(factory_requests.MODULES if selected else ()))
    proof, audit, abi = replay(files, boot, code, report, plan=plan, selected=selected,
                               cover=cover, summary=summary)
    artifacts.update({"abi.json": encoded(abi["factory"]), "exchange.abi.json": encoded(abi["exchange"]),
                      "Certificate.lean": proof.encode(), "Certificate.lean.trust.json": encoded(audit)})
    if create:
        market.write(artifacts, folder)
    else:
        for name, data in artifacts.items():
            if data != snapshot[name]:
                raise ValueError(f"Different factory artifact {name}")
    transactions = len(report["calls"]) if report is not None else 0
    if selected:
        transactions = selected[3]["registrations"] + selected[3]["requests"]
    return dict(scope=scope(selected is not None, cover), trust=audit, **summary, transactions=transactions,
                sha256={k: hashlib.sha256(v).hexdigest() for k, v in artifacts.items()},
                runtimeSHA256=dict(factory=hashlib.sha256(code).hexdigest(),
                                   exchange=hashlib.sha256(body).hexdigest()))


def emit(source):
    files = market.emit(source)
    files[SOURCE] = market.bounded(source / SOURCE, 16384)
    return files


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
    files = emit(args.source)
    from backend.atomic_factory import build
    boot, code = build(next(market.images(files)), compact=args.compact, **schema(files)[0])
    certify(files, boot, code, report, args.out)
    print("Verified deployment, dispatch, rejection, lookup, duplicates, creation paths through CALL and registration, and",
          len(report["calls"]), "concrete transactions")


if __name__ == "__main__":
    main()

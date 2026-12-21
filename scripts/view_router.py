"""Compile and replay read-only routers with ABI, assumed or certified results."""
import hashlib
from pathlib import Path
from tempfile import TemporaryDirectory

import checked
import lake_build
import prove
import static_forward
import verify

MODULE = "Hence.Proof.ViewRouter.Package"
REPORT = "Hence.Proof.ViewRouter.Report"


def show(rows):
    for r in rows:
        claim = r["assume"]
        evidence = f"unproved, on valid reply assume {claim}" if claim else "ABI only, result unrestricted"
        if r["mode"] == "certified":
            evidence = "requires certified peer bytecode"
        print(f"  0x{r['selector']:08x}  {r['method']}({', '.join(r['arguments'])})  {evidence}", flush=True)


def router(address, rows):
    """Only the selector whitelist depends on the number of methods. Every
    method of the same width shares its gate, call and response validation."""
    widths = list(dict.fromkeys(len(row["arguments"]) for row in rows))
    bad = 5 + 11 * len(rows)
    if bad + 4 + 64 * len(widths) > 24576:
        raise ValueError("forwarding router exceeds the runtime size limit")
    if len(set(row["selector"] for row in rows)) != len(rows):
        raise ValueError("duplicate ABI selector")
    code = bytearray.fromhex("5f3560e01c")
    for row in rows:
        pos = bad + 4 + 64 * widths.index(len(row["arguments"]))
        code.extend([0x80, 0x63, *row["selector"].to_bytes(4, "big"), 0x14,
                     0x61, *pos.to_bytes(2, "big"), 0x57])
    code.extend(bytes.fromhex("5b5f5ffd"))
    for n in widths:
        wire = 4 + 32 * n
        good = len(code) + 59
        code.extend([0x5b, 0x60, wire, 0x36, 0x10, 0x34, 0x17, 0x61, *bad.to_bytes(2, "big"), 0x57,
                     0x50, 0x60, max(32, wire), 0x5f, 0x5f, 0x37, 0x60, 32, 0x5f, 0x60, wire,
                     0x5f, 0x73, *bytes.fromhex(address[2:]), 0x5a, 0xfa,
                     0x3d, 0x60, 31, 0x10, 0x16, 0x61, *good.to_bytes(2, "big"), 0x57,
                     0x5b, 0x5f, 0x5f, 0xfd, 0x5b, 0x60, 32, 0x5f, 0xf3])
    return bytes(code)


def client(raw, address, init, rt, base, total, *, linked=False):
    return f"""namespace Hence.StaticViews
open EVM Proof DSL.ViewRouter
{checked.SETTINGS}
def source : List Nat := {list(raw)}
def dest : World.Address := ⟨{address},by decide +kernel⟩
def init : Bytes := {list(init)}
def rt : Bytes := {list(rt)}

{checked.loader(len(rt))}

theorem valid : ((description source).contract dest.val).valid = true := by decide +kernel

theorem certified : Proof.ViewRouter.Delivery source dest init rt {base} {total}{' true' if linked else ''} :=
  Proof.ViewRouter.{'certifyFor' if linked else 'certify'} (by decide +kernel) valid
    (Deployment.ofBoot (Proof.initSpec valid rfl rfl rfl) creation (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

end Hence.StaticViews
"""


def documents(raw, address, init, rt, base, total):
    cert = f"import {MODULE}\n\n" + client(raw, address, init, rt, base, total)
    expected = f"""import {MODULE}
import {REPORT}
namespace Hence.Request
{checked.SETTINGS}
def raw : List Nat := {list(raw)}
def Delivery : Prop :=
  Proof.ViewRouter.Delivery raw ⟨{address},by decide +kernel⟩ {list(init)} {list(rt)} {base} {total}

def exportABI : IO Unit := IO.println ("ABI " ++ (Lean.Json.arr #[
  DSL.abiJson ((DSL.ViewRouter.description raw).contract {address}).abi,
  DSL.ViewRouter.report (DSL.ViewRouter.description raw),
  Lean.toJson (DSL.ViewRouter.description raw).target]).compress)
#eval exportABI
end Hence.Request
"""
    binding = f"""import Expected
import Certificate
namespace Hence.Request
{checked.SETTINGS}
theorem delivered : Delivery := StaticViews.certified
#print axioms delivered
end Hence.Request
"""
    return cert, expected, binding


def compile_router(raw, address, views, assumptions, statements, *peer, images=None):
    if images is None:
        rt = router(address, views["evidence"])
        init = checked.initcode(rt)
    else:
        init, rt = images
    base, _, total = prove.prices(rt, init)
    cert, expected, binding = statements(raw, address, init, rt, base, total, *peer)
    package = {
        "runtime.hex": rt.hex() + "\n",
        "creation.hex": init.hex() + "\n",
        "meter.json": checked.dumps(dict(creationIntrinsic=base, deployment=total, target=address)),
        "assumptions.json": checked.dumps(assumptions),
        "Certificate.lean": cert,
    }
    return package, expected, binding, total


def compare(folder, package, audit=None):
    files = {"abi.json"} if audit is None else {"abi.json", "trust.json"}
    if {p.name for p in folder.iterdir()} != set(package) | files:
        raise ValueError("unexpected or missing forwarding package files")
    for k, v in package.items():
        if (folder / k).read_bytes() != v.encode():
            raise ValueError(f"forwarding package differs from reconstruction in {k}")


def deliver(folder, views, module, package, expected, binding, *, verify_only, audit=None):
    """Compare bytes before replay, then match every ABI and premise with the
    independent Lean report before writing or accepting the package."""
    if verify_only:
        compare(folder, package, audit)
    checked.WORK.mkdir(exist_ok=True)
    lake_build.build(module, REPORT)
    with TemporaryDirectory(dir=checked.WORK) as tmp:
        # This module is selected locally by the verifier. The emitted ABI
        # also includes the forwarding modes and any assumptions on replies.
        profile = "view-" + module.removeprefix("Hence.Proof.ViewRouter.")
        reports = verify.replay(package, Path(tmp), expected, binding, trust_audit=audit, inventory=profile)
    if audit is not None:
        # The linked theorem is checked after both contracts. Its dependencies
        # may only be counted from that replay, never from a peer receipt.
        digest = hashlib.sha256(package["Certificate.lean"].encode()).hexdigest()
        package["trust.json"] = checked.dumps(dict(audit.report, sourceProofSHA256=digest))
        if verify_only and (folder / "trust.json").read_bytes() != package["trust.json"].encode():
            raise ValueError("client trust.json differs from linked replay")
    abi, claims, name, *extra = checked.loads(reports)
    if checked.dumps(claims) != checked.dumps(views["evidence"]) or name != views["peer"]:
        raise ValueError("parsed premises differ from the independent verification report")
    peer = [package["peer-abi.json"]] if "peer-abi.json" in package else []
    if [checked.dumps(a) for a in extra] != peer:
        raise ValueError("peer ABI differs from the independent verification report")
    package["abi.json"] = checked.dumps(abi)
    if verify_only:
        verify.compare_abi({"abi.json": (folder / "abi.json").read_text()}, abi)
    else:
        folder.mkdir()
        for k, v in package.items():
            (folder / k).write_text(v)


def execute(source, folder, at, peer, views, *, peer_package=None, verify_only=False):
    if peer is not None or peer_package is not None:
        raise ValueError("--peer and --peer-package require a certified method")
    address = static_forward.target(at)
    raw = source.read_bytes()
    rows = views["evidence"]
    assumptions = dict(peer=views["peer"], target=address, methods=rows)
    package, expected, binding, total = compile_router(raw, address, views, assumptions, documents)
    deliver(folder, views, MODULE, package, expected, binding, verify_only=verify_only)
    print(f"Kernel replay completed. Target  {address}\nGas  deployment {total}")
    print("Peer code unrestricted. Successful calls forward the first returned word.")
    if any(r["assume"] is not None for r in rows):
        print("Result equations are conditional. No runtime check of the equations.")

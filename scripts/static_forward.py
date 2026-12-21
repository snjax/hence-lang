"""Certify a static ABI call to a fixed address with an optional checked peer."""
import argparse
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import checked
import lake_build
import formula
import library
import place
import prove
import verify

ROOT = checked.ROOT
WORK = checked.WORK
MODES = ("abi", "assumed", "certified")
FIELDS = ("selector", "arity", "creationIntrinsic", "deployment")
CLIENT = ("creation.hex", "runtime.hex", "abi.json", "meter.json", "Certificate.lean")
PEER = ("creation.hex", "runtime.hex", "meter.json", "plan.json")
MODULE = "Hence.Proof.StaticForward.Certified"


def build_modules():
    WORK.mkdir(exist_ok=True)
    lake_build.build(MODULE, "Hence.DSL.Json", "Hence.DSL.Checked.Solver")


def target(address):
    if not re.fullmatch(r"0x[0-9a-fA-F]{40}", address):
        raise ValueError("expected --at 0x followed by 40 hexadecimal digits")
    return address.lower()


def describe(raw):
    with TemporaryDirectory(dir=WORK) as tmp:
        path = Path(tmp) / "Describe.lean"
        path.write_text(f"""import {MODULE}
open Hence
def main : IO Unit := do
  match DSL.StaticForward.parse {list(raw)} with
  | .error msg => throw (IO.userError msg)
  | .ok s =>
    IO.println (Proof.StaticForward.selector s)
    IO.println s.arity
    IO.println (Proof.StaticForward.level s.mode)
""")
        return tuple(map(int, formula.lean("--run", path).strip().splitlines()[-3:]))


def load_peer(folder):
    """Take one snapshot of an independently approved strict checked package."""
    if folder.is_symlink() or not folder.is_dir():
        raise ValueError("--peer-package expects a regular package directory")
    files = list(folder.iterdir())
    if ({p.name for p in files} != set(checked.FILES) or
            any(p.is_symlink() or not p.is_file() for p in files)):
        raise ValueError("--peer-package requires a strict checked package without extra files or trust policies")
    return {p.name: p.read_bytes().decode() for p in files}


def propose(raw, address, peer, *, approved=None):
    selector, n, mode = describe(raw)
    if (mode == 2) != (peer is not None):
        raise ValueError("supply --peer only for 'via Name certified', where it is required")
    rt = bytearray(place.adapter(selector, address))
    rt[1] = rt[30] = 4 + 32*n
    rt[22] = max(32, rt[1])  # reserve one output word even with no inputs
    rt[19] = 63
    rt[55:] = bytes.fromhex("3d601f10166043575b5f5ffd5b60205ff3")
    init = library.initcode(rt)
    base, _, total = prove.prices(rt, init)
    meter = dict(creationIntrinsic=base, deployment=total, selector=selector,
                 arity=n, target=address, mode=MODES[mode])
    result = {"runtime.hex": rt.hex()+"\n", "creation.hex": init.hex()+"\n",
              "meter.json": checked.dumps(meter)}
    if peer is not None:
        code = approved if approved is not None else checked.propose(peer, checked.describe(peer))
        result.update({"peer-"+k:code[k] for k in PEER})
    return result


def values(meter, fields):
    if not all(type(meter[k]) is int and meter[k] >= 0 for k in fields):
        raise ValueError("expected natural numbers for lengths, selectors and prices")
    return " ".join(str(meter[k]) for k in fields)


def documents(raw, address, peer, package, *, approved=None):
    """Reconstruct proof and independent statement without executing package code."""
    meter = checked.loads(package["meter.json"])
    if (not isinstance(meter, dict) or set(meter) != {*FIELDS, "target", "mode"}
            or meter["target"] != address or meter["mode"] not in MODES):
        raise ValueError("invalid client meter or unexpected address")
    fields = values(meter, FIELDS)
    mode = MODES.index(meter["mode"])
    if (mode == 2) != (peer is not None):
        raise ValueError("certified mode requires an approved peer source and vice versa")
    if approved is not None and peer is None:
        raise ValueError("--peer-package requires --peer and certified mode")
    init, rt = [bytes.fromhex(package[k+".hex"]) for k in ("creation", "runtime")]
    client = f"{list(raw)} ⟨{address},by decide +kernel⟩ {list(init)} {list(rt)} {fields}"
    decls = ""
    abi = f"DSL.abiJson ((description {list(raw)}).contract {address}).abi"
    claim = f"Standalone {client} {mode}"
    proof = f"""theorem certified : StaticForward.Standalone source dest init rt {fields} {mode} :=
  ⟨client,by decide +kernel⟩"""
    if peer is not None:
        # The peer plan is checked by the same typed whitelist as a direct build.
        data = {k:package["peer-"+k] for k in PEER}
        if approved is not None:
            for k in PEER:
                if data[k] != approved[k]:
                    raise ValueError(f"linked peer differs from --peer-package in {k}")
        # Reconstruct from the approved source and typed hints. Never import
        # executable text from either package. The linked proof includes this
        # exact checked certificate and its actual entry points.
        standalone = checked.documents(peer, data)[0]
        if approved is not None:
            if approved["Certificate.lean"] != standalone:
                raise ValueError("peer certificate differs from reconstruction for --peer")
            abi = f"Lean.Json.arr #[{abi}, DSL.abiJson (externalSpec {list(peer)}).abi]"
        decls = standalone.split("\n", 1)[1]
        prices = values(checked.loads(data["meter.json"]), checked.FEES)
        initp, rtp = [list(bytes.fromhex(data[k+".hex"])) for k in ("creation", "runtime")]
        plan = checked.hint(data["plan.json"])
        claim = f"Linked {client} {list(peer)} {initp} {rtp} {prices} {plan}"
        proof = f"""theorem certified : StaticForward.Linked source dest init rt {fields}
    Certificate.source Certificate.init Certificate.rt {prices} Certificate.plan :=
  StaticForward.link client Certificate.certified (by decide +kernel)
    (by decide +kernel) (by constructor <;> decide +kernel)"""
    cert = f"""import {MODULE}
{decls}
namespace Hence.StaticAdapter
open EVM Proof
{checked.SETTINGS}

def source : List Nat := {list(raw)}
def init : Bytes := {list(init)}
def rt : Bytes := {list(rt)}
def dest : World.Address := ⟨{address},by decide +kernel⟩

{prove.boot_proof(len(rt))}

theorem valid : ((StaticForward.description source).contract dest.val).valid = true :=
  by decide +kernel

theorem client : StaticForward.Delivery source dest init rt {fields} {mode} :=
  StaticForward.certify (by decide +kernel) valid (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Deployment.ofBoot (Proof.initSpec valid rfl rfl rfl) creation (by decide +kernel))

{proof}

end Hence.StaticAdapter
"""
    expected = f"""import {MODULE}
import Hence.DSL.Json
namespace Hence.Request
open Proof.StaticForward
{checked.SETTINGS}
def Delivery : Prop := {claim}
def exportABI : IO Unit := IO.println ("ABI " ++ ({abi}).compress)
#eval exportABI
end Hence.Request
"""
    binding = f"""import Certificate
import Expected
namespace Hence.Request
{checked.SETTINGS}
theorem delivered : Delivery := Hence.StaticAdapter.certified
#print axioms delivered
end Hence.Request
"""
    return cert, expected, binding


def check(raw, address, peer, package, *, controls=False, approved=None):
    cert, expected, binding = documents(raw, address, peer, package, approved=approved)
    if package.get("Certificate.lean", cert) != cert:
        raise ValueError("supplied proof differs from reconstruction")
    result = {**package, "Certificate.lean":cert}
    with TemporaryDirectory(dir=WORK) as tmp:
        if approved is None:
            profile = "static-Standalone" if peer is None else "static-Linked"
            result["abi.json"] = verify.replay(result, Path(tmp), expected, binding, inventory=profile)
        else:
            # The public view and the pure peer have different mutabilities.
            # Recompute and check both ABIs from their own source in one replay.
            reports = verify.replay({"Certificate.lean": cert}, Path(tmp), expected, binding,
                                    inventory="static-Pinned")
            client_abi, peer_abi = checked.loads(reports)
            verify.compare_abi(package, client_abi)
            if checked.loads(approved["abi.json"]) != peer_abi:
                raise ValueError("peer ABI differs from --peer-package")
            result["abi.json"] = checked.dumps(client_abi)
        if controls:
            mutations(raw, address, peer, package, Path(tmp))
    return result


def mutations(raw, address, peer, package, folder):
    """Try reusing the original proof for altered claims inside Lean."""
    cases = [(raw, address, peer, package), (raw+b"\n", address, peer, package)]
    meter = checked.loads(package["meter.json"])
    for key, value in [("target", f"0x{int(address,16)^16:040x}"),
                       *((k, meter[k]+1) for k in FIELDS)]:
        changed = {**meter, key:value}
        cases.append((raw, changed["target"], peer,
                      {**package, "meter.json":checked.dumps(changed)}))
    # Check the minimum head size, copy width, destination, forwarded width,
    # static opcode, return size, conditional jump and exact return length.
    edits = [("creation", 0), *(("runtime", pc) for pc in (1, 22, 30, 38, 54, 55, 57, 62, 69))]
    if peer is not None:
        cases.append((raw, address, peer+b"\n", package))
        edits += [("peer-creation", 0), ("peer-runtime", -1)]
        prices = checked.loads(package["peer-meter.json"])
        for k in checked.FEES:
            cases.append((raw, address, peer,
                          {**package, "peer-meter.json":checked.dumps({**prices,k:prices[k]+1})}))
        plan = checked.loads(package["peer-plan.json"])
        cases.append((raw, address, peer,
                      {**package, "peer-plan.json":checked.dumps([*plan, ["pop"]])}))
    opposite = "abi" if meter["mode"] != "abi" else "assumed"
    cases.append((raw,address,None,{**package,"meter.json":checked.dumps({**meter,"mode":opposite})}))
    for kind, pc in edits:
        key = kind+".hex"
        b = bytearray.fromhex(package[key])
        b[pc] ^= 1
        cases.append((raw, address, peer, {**package, key:b.hex()}))
    lines = ["import Request", "namespace Hence", "open Proof.StaticForward", checked.SETTINGS]
    for i, entry in enumerate(cases):
        expected = documents(*entry)[1]
        goal = expected.split("def Delivery : Prop := ", 1)[1].split("\n", 1)[0]
        lines.append(f"def Test{i} : Prop := {goal}")
        if i == 0:
            lines.append("example : Test0 := Request.delivered")
        else:
            lines.append(f"example : True := by\n"
                         f"  fail_if_success have bad : Test{i} := Request.delivered\n  trivial")
    path = folder / "Changes.lean"
    path.write_text("\n".join(lines)+"\nend Hence\n")
    lake_build.read(["lean", "--trust=0", f"--root={folder}", path], cwd=ROOT, check=True,
                    env=verify.environment(folder))
    print(f"Lean rejected {len(cases)-1} altered deliveries.")


def execute(source, folder, at, peer=None, *, peer_package=None, verify_only=False, controls=False):
    if peer_package is not None and peer is None:
        raise ValueError("--peer-package requires --peer and certified mode")
    approved = load_peer(peer_package) if peer_package is not None else None
    build_modules()
    address = target(at)
    raw, other = source.read_bytes(), peer.read_bytes() if peer is not None else None
    keys = set(CLIENT)
    if other is not None:
        keys.update("peer-"+k for k in PEER)
    if verify_only:
        if {p.name for p in folder.iterdir()} != keys:
            raise ValueError("unexpected or missing client/peer files")
        package = {k:(folder/k).read_bytes().decode() for k in keys}
    else:
        if folder.exists() and {p.name for p in folder.iterdir()} - keys:
            raise ValueError("use a separate output directory for this profile")
        package = propose(raw, address, other, approved=approved)
    result = check(raw, address, other, package, controls=controls, approved=approved)
    if not verify_only:
        folder.mkdir(exist_ok=True, parents=True)
        for k,v in result.items():
            (folder/k).write_text(v)
    print("Kernel replay completed.", result["meter.json"].strip())
    if approved is not None:
        print(f"Peer package matched  {peer_package}")
    mode = checked.loads(result["meter.json"])["mode"]
    if mode == "certified":
        print(f"Installation premise  {address} must contain the verified peer runtime")
    elif mode == "assumed":
        print("Conditional result  The declared formula assumes matching successful peer replies.")
    else:
        print("ABI only  The peer's return value has no assumed arithmetic meaning.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("--at", required=True, help="approved external address (20 bytes)")
    p.add_argument("--peer", type=Path, help="approved external checked source for certified mode")
    p.add_argument("--peer-package", type=Path, help="pin the exact strict checked build of --peer")
    p.add_argument("--controls", action="store_true", help="replay byte and source substitution tests")
    output = p.add_mutually_exclusive_group(required=True)
    output.add_argument("--out", type=Path)
    output.add_argument("--verify", type=Path)
    args = p.parse_args()
    execute(args.source, args.out or args.verify, args.at, args.peer, peer_package=args.peer_package,
            verify_only=args.verify is not None, controls=args.controls)


if __name__ == "__main__":
    main()

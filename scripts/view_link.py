"""Link a whitelist of uint256 views to a strict scalar peer at a fixed address."""
import hashlib
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import checked
import prove
import static_forward
import verify
import verify_auto
import view_router

MODULE = "FormalEVM.Proof.ViewRouter.Linked"


def documents(raw, address, init, rt, base, total, source, boot, server, proof):
    # The received peer proof has already been compared to this reconstruction.
    # Replay its reconstruction in the same strict certificate as the router.
    cert = f"""import {MODULE}
{proof.decode()}
{view_router.client(raw, address, init, rt, base, total, linked=True)}
namespace FormalEVM.StaticViews
{checked.SETTINGS}
theorem paired : Proof.ViewRouter.Linked source dest init rt {base} {total}
    Generated.source Generated.creation Generated.code Generated.spec Generated.layout
    Generated.assignments :=
  ⟨certified, Generated.verified, by decide +kernel, by decide +kernel⟩
end FormalEVM.StaticViews
"""
    expected = f"""import {MODULE}
import {view_router.REPORT}
import FormalEVM.DSL.Source.Json
namespace FormalEVM.Request
{checked.SETTINGS}
def raw : List Nat := {list(raw)}
def peer : List Nat := {list(source)}
def Delivery : Prop :=
  Proof.ViewRouter.Paired raw ⟨{address},by decide +kernel⟩ {list(init)} {list(rt)} {base} {total}
    peer {list(boot)} {list(server)}

#eval match DSL.Source.parse peer with
  | .error _ => throw (IO.userError "invalid scalar peer")
  | .ok p => IO.println ("ABI " ++ (Lean.Json.arr #[
      DSL.abiJson ((DSL.ViewRouter.description raw).contract {address}).abi,
      DSL.ViewRouter.report (DSL.ViewRouter.description raw),
      Lean.toJson (DSL.ViewRouter.description raw).target,
      p.abiJson]).compress)
end FormalEVM.Request
"""
    binding = f"""import Expected
import Certificate
namespace FormalEVM.Request
{checked.SETTINGS}
theorem delivered : Delivery := StaticViews.paired.paired
#print axioms delivered
end FormalEVM.Request
"""
    return cert, expected, binding


def select(views, parsed):
    """Fast diagnostics. The Lean obligation checks the same subset from bytes."""
    if "constructor" in parsed:
        raise ValueError("certified scalar peers do not support constructor arguments")
    if parsed["ast"]["contract"]["name"] != views["peer"]:
        raise ValueError("approved scalar peer name differs from the via target")
    methods = {m["name"]: m for m in parsed["abi"] if m["type"] == "function"}
    for row in views["evidence"]:
        name = row["method"]
        m = methods.get(name)
        if not m or m["stateMutability"] not in ("pure", "view"):
            raise ValueError(f"{name} is not a pure or view method of the approved peer")
        if ([x["type"] for x in m["inputs"]] != ["uint256"] * len(row["arguments"])
                or [x["type"] for x in m["outputs"]] != ["uint256"]):
            raise ValueError(f"ABI mismatch for {name}")


def conditions(views, address, server):
    return dict(peer=views["peer"], target=address, methods=views["evidence"],
                verification="strict", peerRuntimeSha256=hashlib.sha256(server).hexdigest(),
                theorem="FormalEVM.Proof.ViewRouter.Linked.resolve",
                assumptions=[
                    "An ordinary frame executes the certified client runtime.",
                    "The target holds the certified peer runtime at this call.",
                    "Peer storage satisfies IR.Auto.Good for the certified layout and contract.",
                    "Transaction-original peer storage values are 256-bit words."],
                runtimeCodeCheck=False,
                effect="Successful replies are peer DSL results with the client owner as sender.",
                availability="Peer rejection, call depth and gas limits can prevent success.")


def execute(source, folder, at, peer, views, *, peer_package=None, verify_only=False):
    if peer is None or peer_package is None:
        raise ValueError("certified scalar views require --peer and --peer-package")
    address = static_forward.target(at)
    if int(address, 16) in range(1, 11):
        raise ValueError("the scalar peer must occupy a non-precompile address")
    if not peer_package.is_dir() or peer_package.is_symlink() or (peer_package / "trust.json").exists():
        raise ValueError("--peer-package must be a strict scalar package")
    raw, other = source.read_bytes(), peer.read_bytes()
    parsed = verify_auto.parse(other)
    select(views, parsed)
    boot, server, proof, _ = verify_auto.evidence(peer_package, other, parsed)
    rows = views["evidence"]
    rt = view_router.router(address, rows)
    init = checked.initcode(rt)
    base, _, total = prove.prices(rt, init)
    cert, expected, binding = documents(raw, address, init, rt, base, total, other, boot, server, proof)
    package = {
        "runtime.hex": rt.hex() + "\n",
        "creation.hex": init.hex() + "\n",
        "peer-runtime.hex": "0x" + server.hex() + "\n",
        "peer-creation.hex": "0x" + boot.hex() + "\n",
        "peer-abi.json": checked.dumps(parsed["abi"]),
        "meter.json": checked.dumps(dict(creationIntrinsic=base, deployment=total, target=address)),
        "assumptions.json": checked.dumps(conditions(views, address, server)),
        "Certificate.lean": cert,
    }
    if verify_only:
        if {p.name for p in folder.iterdir()} != {*package, "abi.json"}:
            raise ValueError("unexpected or missing scalar forwarding files")
        for k, v in package.items():
            if (folder / k).read_bytes() != v.encode():
                raise ValueError(f"scalar forwarding differs from reconstruction in {k}")
    subprocess.run(["lake", "build", MODULE, view_router.REPORT], cwd=checked.ROOT, check=True)
    with TemporaryDirectory(dir=checked.WORK) as tmp:
        reports = verify.replay(package, Path(tmp), expected, binding)
    abi, selected, name, peer_abi = checked.loads(reports)
    if (checked.dumps(selected) != checked.dumps(rows) or name != views["peer"]
            or checked.dumps(peer_abi) != package["peer-abi.json"]):
        raise ValueError("peer or method list differs from the independent verification report")
    package["abi.json"] = checked.dumps(abi)
    if verify_only:
        verify.compare_abi({"abi.json": (folder / "abi.json").read_text()}, abi)
    else:
        folder.mkdir()
        for k, v in package.items():
            (folder / k).write_text(v)
    print(f"Strict replay completed for both contracts. Target  {address}\nGas  client deployment {total}")
    print(f"Peer package matched  {peer_package}")
    print("Assumes installed runtimes, valid peer storage and 256-bit original values.")
    print("No runtime code check. See assumptions.json for the full conditions.")

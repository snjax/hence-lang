"""Build and independently replay a public subset of one certified pure library."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import binary_source
import checked
import library
import prove
import static_forward
import verify

MODULE = "FormalEVM.Proof.LibraryLink"
SUPPORT = (MODULE, "FormalEVM.Proof.LibraryBranch", "FormalEVM.Proof.LibraryFast",
           "FormalEVM.Proof.LibraryHash", "FormalEVM.Proof.Relocate", "FormalEVM.Proof.Guarded",
           "FormalEVM.Proof.Average", "FormalEVM.DSL.Json", "FormalEVM.IR.Formula")
LAYOUTS = {"branch": {"branch": True}, "relative": {"relative": True}, "fast": {},
           "shift": {"fast": False}, "standard": {"compact": False}}


def packet(folder):
    if folder.is_symlink() or not folder.is_dir():
        raise ValueError("expected a regular package directory")
    paths = list(folder.iterdir())
    if any(p.is_symlink() or not p.is_file() for p in paths):
        raise ValueError("package must contain only regular files")
    return {p.name: p.read_bytes().decode() for p in paths}


def reconstruct(source, folder, approved, layout):
    """Never import proof text from an external package. Replay a matching
    library layout selected from the same finite policies as library.py."""
    if approved is not None:
        if "meter.json" not in approved:
            raise ValueError("missing library meter in --peer-package")
        order = verify.library_order(checked.loads(approved["meter.json"]))
        required = {*static_forward.CLIENT, *("inline-" + key + ".hex" for key in order)}
        if set(approved) != required:
            raise ValueError("--peer-package requires a strict library without extra files or trust policies")
    if layout is not None and (not isinstance(layout, str) or layout not in LAYOUTS):
        raise ValueError("unknown linked library layout")
    choices = (layout,) if layout else LAYOUTS if approved is not None else ("branch",)
    for variant in choices:
        try:
            files = library.package(source, folder, **LAYOUTS[variant])
        except ValueError:
            if len(choices) == 1:
                raise
            continue
        if approved is None or all(approved.get(k) == v for k, v in files.items()):
            return variant, files
        # A pinned linear library may use the older monolithic entry proof.
        # Match even that proof byte for byte, then replay the split version
        # against exactly the same source, ABI, instructions and prices.
        if all(approved.get(k) == v for k, v in files.items() if k != "Certificate.lean"):
            compact = LAYOUTS[variant].get("compact", True)
            if approved["Certificate.lean"] == library.previous_certificate(source, folder, files, compact=compact):
                return variant, files
    raise ValueError("no reconstructed strict proof matches --peer-package and --peer")


def router(address, selectors):
    """Ordered selector whitelist, one length/value gate, one STATICCALL."""
    bad = 5 + 11 * len(selectors)
    if bad + 59 > 255:
        raise ValueError("the short creation header permits at most 17 forwarded methods")
    code = bytearray.fromhex("5f3560e01c")
    for tag in selectors:
        code.extend([0x80, 0x63, *tag.to_bytes(4, "big"), 0x14, 0x61, 0, bad + 4, 0x57])
    code.extend(bytes.fromhex("5b5f5ffd5b60443610341761"))
    code.extend([0, bad, 0x57])
    code.extend(bytes.fromhex("5060445f5f3760205f60445f73" + address[2:] + "5afa1561"))
    code.extend([0, bad, 0x57, 0x60, 32, 0x5f, 0xf3])
    return bytes(code), bad


def propose(address, views, layout, files):
    meter = checked.loads(files["meter.json"])
    order = verify.library_order(meter)
    ids = []
    for name in views["methods"]:
        if name not in order:
            raise ValueError(f"method {name} is not in the approved library")
        ids.append(order.index(name))
    selectors = [meter["methods"][key]["selector"] for key in views["methods"]]
    rt, bad = router(address, selectors)
    init = library.initcode(rt)
    base, _, total = prove.prices(rt, init)
    client = dict(creationIntrinsic=base, deployment=total, target=address, mode="certified",
                  indices=ids, selectors=selectors, reject=bad, libraryLayout=layout)
    return {"runtime.hex": rt.hex()+"\n", "creation.hex": init.hex()+"\n",
            "meter.json": checked.dumps(client),
            **{"peer-"+k: v for k, v in files.items() if k != "Certificate.lean"}}


def documents(raw, source, address, package, library_proof):
    """Independently bind every emitted byte, row, selector and deployment price."""
    peer = {k[5:]: v for k,v in package.items() if k.startswith("peer-")}
    name, translation, server = verify.library_fields(source, peer)
    client = checked.loads(package["meter.json"])
    costs = static_forward.values(client, ("creationIntrinsic", "deployment", "reject"))
    ids, selectors = client["indices"], client["selectors"]
    if not all(isinstance(ns, list) and all(type(n) is int and n >= 0 for n in ns)
               for ns in (ids, selectors)):
        raise ValueError("malformed row or selector list")
    fields = f"{costs} {ids} {selectors}"
    init, rt = [list(bytes.fromhex(package[key+".hex"])) for key in ("creation", "runtime")]
    cert = f"""import {MODULE}
{library_proof}

namespace FormalEVM.StaticLibrary
open EVM Proof DSL.LibraryForward
{checked.SETTINGS}
def source : List Nat := {list(raw)}
def dest : World.Address := ⟨{address},by decide +kernel⟩
def init : Bytes := {init}
def rt : Bytes := {rt}
abbrev target := Examples.{name}

{prove.boot_proof(len(rt))}

theorem valid : ((description source).contract dest.val).valid = true := by decide +kernel

theorem certified : LibraryRouter.Linked source dest init rt {fields}
    {server} where
  parsed := by decide +kernel
  valid := valid
  creation := Deployment.ofBoot (Proof.initSpec valid rfl rfl rfl) creation (by decide +kernel)
  peer := Certificates.{name}.certified
  target := by decide +kernel
  ordinary := by decide +kernel
  complete := by decide +kernel
  names := by decide +kernel
  tags := by decide +kernel
  abi := by decide +kernel
  program := by decide +kernel

end FormalEVM.StaticLibrary
"""
    expected = f"""import {MODULE}
import FormalEVM.DSL.Json
import FormalEVM.Proof.LibraryHash
namespace FormalEVM.Request
{binary_source.model(source)}
{checked.SETTINGS}
def raw : List Nat := {list(raw)}
def Delivery : Prop :=
  {translation} ∧
  Proof.LibraryRouter.Delivery raw ⟨{address},by decide +kernel⟩ {init} {rt} {fields}
    {server}

#eval IO.println ("ABI " ++ (Lean.Json.arr #[
  DSL.abiJson ((DSL.LibraryForward.description raw).contract {address}).abi,
  DSL.abiJson target.abi]).compress)
end FormalEVM.Request
"""
    binding = f"""import Expected
import Certificate
namespace FormalEVM.Request
{checked.SETTINGS}
theorem delivered : Delivery := by
  refine DSL.BinarySource.exactSource target.sourceBytes Examples.{name}.translated ?_ ?_
  decide +kernel
  intro translated
  exact ⟨translated,rfl,Certificates.{name}.creation,StaticLibrary.certified.package⟩
#print axioms delivered
end FormalEVM.Request
"""
    return cert, expected, binding


def execute(source, folder, at, peer, views, *, peer_package=None, verify_only=False):
    if peer is None:
        raise ValueError("multiple certified views require --peer with a pure library source")
    raw, other = source.read_bytes(), peer.read_bytes().decode()
    address = static_forward.target(at)
    if int(address, 16) in range(1, 11):
        raise ValueError("the library must occupy a non-precompile address")
    if binary_source.name(other) != views["peer"]:
        raise ValueError("the approved library name differs from the via target")
    approved = packet(peer_package) if peer_package is not None else None
    supplied = packet(folder) if verify_only else None
    layout = None
    if supplied is not None:
        meter = checked.loads(supplied.get("meter.json", "null"))
        if not isinstance(meter, dict) or "libraryLayout" not in meter:
            raise ValueError("expected a certified library client meter")
        layout = meter["libraryLayout"]
    checked.WORK.mkdir(exist_ok=True)
    subprocess.run(["lake", "build", *SUPPORT], cwd=checked.ROOT, check=True)
    with TemporaryDirectory(dir=checked.WORK) as tmp:
        variant, files = reconstruct(other, Path(tmp), approved, layout)
        package = propose(address, views, variant, files)
        if supplied is not None:
            if set(supplied) != {*package, "Certificate.lean", "abi.json"}:
                raise ValueError("unexpected or missing client/peer files")
            for k, v in package.items():
                if supplied[k] != v:
                    raise ValueError(f"linked package differs from reconstruction in {k}")
        cert, expected, binding = documents(raw, other, address, package, files["Certificate.lean"])
        if supplied is not None and supplied["Certificate.lean"] != cert:
            raise ValueError("client or peer certificate differs from reconstruction")
        package["Certificate.lean"] = cert
        reports = verify.replay(package, Path(tmp), expected, binding)
        client_abi, peer_abi = checked.loads(reports)
        if approved is not None and checked.loads(approved["abi.json"]) != peer_abi:
            raise ValueError("peer ABI differs from --peer-package")
        if supplied is not None:
            verify.compare_abi(supplied, client_abi)
        package["abi.json"] = checked.dumps(client_abi)
    if not verify_only:
        folder.mkdir()
        for k,v in package.items():
            (folder/k).write_text(v)
    print("Kernel replay completed.", package["meter.json"].strip())
    if approved is not None:
        print(f"Peer package matched  {peer_package}")
    print(f"Installation premise  {address} must contain the verified library runtime")

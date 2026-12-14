"""Emit and replay a checked STATICCALL client for a two-word view."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import formula
import library
import place
import oracle_library
import prove
import verify


def model(source):
    return f"""def raw : List Nat := {list(source.encode("ascii"))}
def spec : DSL.Forward.Spec :=
  (DSL.Forward.parse raw).toOption.getD ⟨"","","",none⟩
"""


def package(source, address, folder):
    proposal = folder / "Proposal.lean"
    proposal.write_text(f"""import FormalEVM.DSL.Forward
import FormalEVM.DSL.Json
import FormalEVM.EVM.Keccak
open FormalEVM
{model(source)}
def main : IO Unit := do
  let .ok s := DSL.Forward.parse raw | throw (IO.userError "invalid view declaration")
  IO.println (EVM.methodID s.signature.canonical)
  IO.println s.promise.isSome
  IO.println (DSL.abiJson (s.contract {address}).abi).compress
""")
    sig, mode, abi = formula.lean("--run", proposal).strip().splitlines()[-3:]
    selector = int(sig)
    rt = bytearray(place.adapter(selector, address))
    rt[19] = 63
    rt[55:] = bytes.fromhex("3d601f10166043575b5f5ffd5b60205ff3")
    init = library.initcode(rt)
    base, _, total = prove.prices(rt, init)
    meter = dict(creationIntrinsic=base, deployment=total, target=address,
                 selector=f"0x{selector:08x}", assumed=mode == "true")
    certificate = f"""import FormalEVM.Proof.OracleABI

namespace FormalEVM.Certificates.Adapter
open EVM Proof
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

{model(source)}
def init : Bytes := {list(init)}
def rt : Bytes := {list(rt)}
def dest : World.Address := ⟨{address},by decide +kernel⟩

{prove.boot_proof(len(rt))}
theorem valid : (spec.contract dest.val).valid = true := by decide +kernel

theorem certified : OracleClient.Delivery raw dest init rt {selector} {base} {total} {mode} :=
  OracleClient.certify (s := spec) (by decide +kernel) valid
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Deployment.ofBoot (Proof.initSpec valid rfl rfl rfl) creation (by decide +kernel))

end FormalEVM.Certificates.Adapter
"""
    return {"creation.hex":init.hex()+"\n", "runtime.hex":rt.hex()+"\n",
            "meter.json":json.dumps(meter, sort_keys=True, indent=2)+"\n",
            "abi.json":json.dumps(json.loads(abi), indent=2, sort_keys=True)+"\n",
            "Certificate.lean":certificate}



def bare(source, address, files):
    meter = json.loads(files["meter.json"], object_pairs_hook=verify.unique)
    if (not isinstance(meter, dict) or
        set(meter) != {"target","selector","assumed","creationIntrinsic","deployment"} or
        meter["target"] != address or type(meter["assumed"]) is not bool or
        not re.fullmatch("0x[0-9a-f]{8}", meter["selector"]) or
        not all(type(meter[k]) is int and meter[k] >= 0 for k in ("creationIntrinsic","deployment"))):
        raise ValueError("Unexpected destination or meter")
    init, rt = (list(bytes.fromhex(files[k+".hex"])) for k in ("creation","runtime"))
    return f"""import FormalEVM.Proof.OracleABI
import FormalEVM.DSL.Json

namespace FormalEVM.Request
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
{model(source)}
def Delivery : Prop := Proof.OracleClient.Delivery raw ⟨{address},by decide +kernel⟩
  {init} {rt} {meter["selector"]} {meter["creationIntrinsic"]} {meter["deployment"]}
  {str(meter["assumed"]).lower()}

#eval IO.println ("ABI " ++ (DSL.abiJson (spec.contract {address}).abi).compress)
end FormalEVM.Request
""", """import Expected
import Certificate
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem FormalEVM.Request.delivered : FormalEVM.Request.Delivery :=
  FormalEVM.Certificates.Adapter.certified
#print axioms FormalEVM.Request.delivered
"""


def obligation(source, address, files, body=None, plan=None):
    claim = bare(source, address, files)
    return claim if body is None else oracle_library.obligation(claim[0], body, files, plan)


def controls(source, address, files, folder, body=None, plan=None):
    cases = [(source,address,files), (source+"\n",address,files)]
    meter = json.loads(files["meter.json"])
    if meter["assumed"]:
        cases.append((source.replace(" / "," + ") if " / " in source else
                      source.split("assume",1)[0]+"}",address,files))
    for key, value in {
        "assumed":not meter["assumed"], "selector":f"0x{int(meter['selector'],16)^1:08x}",
        "target":f"0x{int(address,16)^16:040x}",
        "deployment":meter["deployment"]+1, "creationIntrinsic":meter["creationIntrinsic"]+1,
    }.items():
        changed = {**meter,key:value}
        cases.append((source,changed["target"],{**files,"meter.json":json.dumps(changed)}))
    for key, pos in [("creation",0),("runtime",54),("runtime",57),("runtime",19)]:
        raw = bytearray.fromhex(files[key+".hex"])
        raw[pos] ^= 1
        cases.append((source,address,{**files,key+".hex":raw.hex()}))
    cases = [(*entry,body) for entry in cases]
    if body is not None:
        cases.append((source,address,files,body+"\n"))
        for key in ("library-creation.hex", "library-runtime.hex"):
            raw = bytearray.fromhex(files[key])
            raw[-1] ^= 1
            cases.append((source,address,{**files,key:raw.hex()},body))
        prices = json.loads(files["library-meter.json"])
        for key in ("creationIntrinsic","deployment"):
            changed = {**prices,key:prices[key]+1}
            cases.append((source,address,{**files,"library-meter.json":json.dumps(changed)},body))
    checks = []
    for src,addr,data,lib in cases:
        if plan and addr != address:
            site = {**plan, "library":addr}
            checks.append((src,addr,{**data,"plan.json":place.encode_plan(site)},lib,site))
        else:
            checks.append((src,addr,data,lib,plan))
    if plan:
        for key in ("sender","nonce","client"):
            changed = {**plan,key:plan[key]+1 if key == "nonce" else address}
            checks.append((source,address,{**files,"plan.json":place.encode_plan(changed)},body,changed))
    blocks = ["import Request"]
    for i, item in enumerate(checks):
        goal = obligation(*item)[0]
        ns = f"FormalEVM.Change{i}"
        claim = goal[goal.index("namespace FormalEVM.Request"):goal.index("#eval")]
        proof = "FormalEVM.Request.delivered"
        check = (f"example : Delivery := {proof}" if i == 0 else
                 f"example : True := by\n  fail_if_success have altered : Delivery := {proof}\n  trivial")
        blocks.append(claim.replace("FormalEVM.Request",ns)+f"{check}\nend {ns}\n")
    path = folder / "Changes.lean"
    path.write_text("\n".join(blocks))
    subprocess.run(["lean","--trust=0",f"--root={folder}",path], cwd=formula.ROOT,
                   env=verify.environment(folder), check=True)
    print(f"Lean rejected {len(checks)-1} altered deliveries")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    site = parser.add_mutually_exclusive_group(required=True)
    site.add_argument("--at", help="Use installed code at this address")
    site.add_argument("--sender", help="Prove consecutive CREATEs for library and client")
    parser.add_argument("--nonce", type=int)
    parser.add_argument("--library", type=Path, help="Bind a verified pure library at this address")
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.nonce is not None and not args.sender:
        parser.error("--nonce requires --sender")
    if args.sender and not args.library:
        parser.error("--sender requires --library")
    plan = oracle_library.derive(args.sender,args.nonce or 0) if args.sender else None
    address = plan["library"] if plan else args.at.lower()
    place.intent("view", address)
    source = args.source.read_bytes().decode("ascii")
    root = args.output
    verify.WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=verify.WORK) as tmp:
        folder = Path(tmp)
        files = package(source, address, folder)
        body = args.library.read_bytes().decode("ascii") if args.library else None
        if body is not None:
            files = oracle_library.extend(files, body, folder, plan)
        replay = verify.replay if body is None else oracle_library.replay
        replay(files, folder, *obligation(source,address,files,body,plan))
        if args.controls:
            controls(source,address,files,folder,body,plan)
        if root.is_symlink() or (root.exists() and any(
                p.is_symlink() or not p.is_file() or p.name not in files for p in root.iterdir())):
            raise ValueError("Expected a dedicated output directory")
        if args.check:
            if {p.name:p.read_bytes() for p in root.iterdir()} != {
                    k:v.encode() for k,v in files.items()}:
                raise ValueError("Changed artifacts")
        else:
            root.mkdir(parents=True,exist_ok=True)
            for name,data in files.items():
                (root/name).write_text(data)
        print(files["meter.json"])
        hashes = {key:hashlib.sha256(value.encode()).hexdigest() for key,value in files.items()}
        print(f"Replayed {root.name}. SHA256 "+json.dumps(hashes,sort_keys=True))


if __name__ == "__main__":
    main()

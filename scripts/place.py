"""Compile one public method twice, locally and via a linked STATICCALL."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import binary_source
import formula
import library
import prove
import verify


def intent(method, address):
    if not re.fullmatch(r"[a-zA-Z_][a-zA-Z0-9_]*", method):
        raise ValueError("Expected a method identifier")
    if not re.fullmatch(r"0x[0-9a-fA-F]{40}", address) or int(address, 16) <= 10:
        raise ValueError("Expected a nonzero, non-precompile 20-byte address")


def derive(sender, nonce):
    if not re.fullmatch(r"0x[0-9a-fA-F]{40}", sender) or int(sender,16) <= 10:
        raise ValueError("Expected a 20-byte sender outside the precompiles")
    if not 0 <= nonce <= (1 << 64) - 4:
        raise ValueError("Not enough nonces for three creations")
    output = formula.lean("--run", "scripts/ComputeCreate.lean", str(int(sender,16)), str(nonce))
    addresses = [f"0x{int(n):040x}" for n in output.splitlines()]
    if len(addresses) != 3:
        raise ValueError("Expected three CREATE addresses")
    return dict(sender=sender.lower(), nonce=nonce,
                library=addresses[0], inline=addresses[1], static=addresses[2])


def model(name, index):
    return f"""namespace Hence.Examples
def {name}Client : DSL.Contract :=
  Proof.LibraryClient.project {name} ({name}.methods[{index}]'(by decide +kernel))
theorem {name}Client.checked : {name}Client.valid = true := by decide +kernel
end Hence.Examples
"""


def local_code(source, index, method, folder):
    name = binary_source.name(source)
    client = name+"Client"
    declaration = model(name, index)
    proposal = folder / "Local.lean"
    proposal.write_text(formula.producer(source, index))
    values = dict(re.findall(r"^(METHOD|SIG|MODE|PROOF|CODE|INIT) (.+)$",
                             formula.lean("--run", proposal), re.M))
    if values["METHOD"] != method:
        raise ValueError("Method selection differs from the source")
    rt, init = (bytes.fromhex(values[k]) for k in ("CODE", "INIT"))
    hint = ("InRange.finish " if values["MODE"] == "plain" else "") + values["PROOF"]
    proof = prove.render(client, method, str(int(values["SIG"])), hint, rt, init,
                         source=declaration, plain=values["MODE"] == "plain")
    price = prove.prefix(rt)[1]
    return rt, init, proof, price + 23, price + 15


def adapter(selector, address):
    return (bytes.fromhex("6044361034175f3560e01c63") + selector.to_bytes(4, "big")
            + bytes.fromhex("1817603a5760445f5f3760205f60445f73") + bytes.fromhex(address[2:])
            + bytes.fromhex("5afa603e575b5f5ffd5b60205ff3"))


def meter(rt, init, good, bad):
    base, _, total = prove.prices(rt, init)
    return dict(creationIntrinsic=base, deployment=total, successFrame=good, revertFrame=bad)


def cold(row):
    return row["successFrame"]+2708, row["revertFrame"]+2707 if row["revertFrame"] else 0


def package(source, method, address, folder, *, rebuilt=None):
    intent(method, address)
    name = binary_source.name(source)
    lib = library.package(source, folder) if rebuilt is None else dict(rebuilt)
    rows = json.loads(lib["meter.json"])
    if method not in rows["order"]:
        raise ValueError(f"No method {method!r} in the approved library")
    index = rows["order"].index(method)
    row = rows["methods"][method]
    rt, init, proof, good, bad = local_code(source, index, method, folder)
    static = adapter(row["selector"], address)
    boot = library.initcode(static)
    report = dict(target=address, method=method, selector=row["selector"],
                  inline=meter(rt, init, good, bad), static=meter(static, boot, *cold(row)))
    src = lib.pop("Certificate.lean") + "\n" + proof
    imports = ["import Hence.Proof.LibraryPlacement"]
    lines = []
    for line in src.splitlines():
        if line.startswith("import "):
            if line not in imports:
                imports.append(line)
        else:
            lines.append(line)
    proof = "\n".join(imports+lines) + f"""
namespace Hence.Certificates.{name}Remote
open EVM Proof
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

def rt : Bytes := {list(static)}
def init : Bytes := {list(boot)}
{prove.boot_proof(len(static))}

theorem price : Proof.Deployment.Price Examples.{name}Client init rt
    {report["static"]["creationIntrinsic"]} {report["static"]["deployment"]} :=
  Proof.Deployment.ofBoot {name}Client.certified.initSpec creation (by decide +kernel)

theorem localPrice : Proof.Deployment.Price Examples.{name}Client {name}Client.init {name}Client.rt
    {report["inline"]["creationIntrinsic"]} {report["inline"]["deployment"]} :=
  Proof.Deployment.derived {name}Client.certified (by decide +kernel)

theorem paired : Proof.LibraryClient.Paired Examples.{name} "{method}" ⟨{address},by decide⟩
    {name}.row{index} {name}.rt {name}Client.rt rt {good} {bad} :=
  Proof.LibraryClient.pair {name}.certified (by simp [{name}.rows]) rfl
    {name}Client.certified (by decide +kernel) rfl

end Hence.Certificates.{name}Remote
"""
    return {**{"library-"+k:v for k,v in lib.items()}, "Certificate.lean":proof,
            "inline-runtime.hex":rt.hex()+"\n", "inline-creation.hex":init.hex()+"\n",
            "static-runtime.hex":static.hex()+"\n", "static-creation.hex":boot.hex()+"\n",
            "meter.json":json.dumps(report, indent=2, sort_keys=True)+"\n"}


def obligation(source, method, address, files, plan=None, *, both_abis=False, rule=None):
    """The client selection is supplied by the user, independent of compiler output."""
    intent(method, address)
    name = binary_source.name(source)
    lib = {k.removeprefix("library-"):v for k,v in files.items() if k.startswith("library-")}
    library_goal, library_term = verify.library_obligation(source, lib)
    library_goal = library_goal.partition("def exportABI :")[0].replace("def Delivery :", "def Installed :")
    library_term = library_term.split("Delivery :=", 1)[1].partition("#print")[0].strip()
    rows = json.loads(lib["meter.json"], object_pairs_hook=verify.unique)
    index = rows["order"].index(method)
    row = rows["methods"][method]
    data = json.loads(files["meter.json"], object_pairs_hook=verify.unique)
    if set(data) != {"method","target","selector","inline","static"} or (
            data["method"] != method or data["target"] != address or
            type(data["selector"]) is not int or data["selector"] != row["selector"]):
        raise ValueError("Mismatched address, selector or method")
    for kind in ["inline", "static"]:
        prices = data[kind]
        if set(prices) != {"creationIntrinsic","deployment","successFrame","revertFrame"} or not all(
                type(n) is int and n >= 0 for n in prices.values()):
            raise ValueError("Malformed prices")
    local, remote = data["inline"], data["static"]
    # Put the cold prices directly into the target of the kernel check.
    # A zero failure price records that the plain path has no arithmetic error.
    if not row["revertFrame"] and remote["revertFrame"]:
        raise ValueError("Plain method has no arithmetic failure price")

    def code(key):
        return list(bytes.fromhex(files[key+".hex"]))

    extra = ""
    conclusion = "Hence.Request.claim"
    if plan is not None:
        if address != plan["library"] or files.get("plan.json") != encode_plan(plan):
            raise ValueError("Package does not match the requested CREATE sequence")
        sites = f"⟨{address},{plan['inline']},{plan['static']}⟩"
        extra = f""" ∧
  Proof.LibraryClient.Program target "{method}" {sites} {plan["sender"]} {plan["nonce"]}
    {code("library-creation")} {code("library-runtime")}
    {code("inline-creation")} {code("inline-runtime")}
    {code("static-creation")} {code("static-runtime")}
    {rows["creationIntrinsic"]} {rows["deployment"]}
    {local["creationIntrinsic"]} {local["deployment"]}
    {remote["creationIntrinsic"]} {remote["deployment"]}
    {data["selector"]} {local["successFrame"]} {local["revertFrame"]}
    {row["successFrame"]} {row["revertFrame"]}"""
        conclusion = f"""by
  refine ⟨Hence.Request.claim,Hence.Proof.LibraryClient.Delivery.program
    Hence.Request.claim.2.2 Hence.Certificates.{name}.certified ?_⟩
  unfold Hence.Proof.LibraryClient.Sites.derived Hence.EVM.Create.Sequence
  decide +kernel"""
    target = "Claim" + extra
    imports = ""
    if rule is not None:
        import binary_property
        law = binary_property.law(rule)
        imports = "import Hence.Proof.LibraryProperty\n"
        target = f"""({target}) ∧
  DSL.Property.Binary.Claim target.sourceBytes "{method}" {law} ∧
  Proof.LibraryClient.Satisfies {law} ⟨{address},by decide⟩
    {code("library-runtime")} {code("inline-runtime")} {code("static-runtime")}
    {data["selector"]} {local["successFrame"]} {local["revertFrame"]}
    {row["successFrame"]} {row["revertFrame"]}"""
        placement_proof = conclusion.replace("\n", "\n    ")
        conclusion = f"""by
  refine ⟨?_, Hence.ModelCertificate.certified, ?_⟩
  · exact ({placement_proof})
  · exact Hence.Proof.LibraryClient.Delivery.lift Hence.Request.claim.2.2
      Hence.Request.claim.1.2.2.2 (Hence.ModelCertificate.certified.resolve Hence.Request.claim.1.1)"""
    report = ("Lean.Json.arr #[DSL.abiJson client.abi, DSL.abiJson target.abi]" if both_abis
              else "DSL.abiJson client.abi")
    return f"""import Hence.Proof.LibraryCreate
{imports}{library_goal}
def Claim : Prop :=
  Installed ∧
  (∀ j : World.Execution.State, j.warm ⟨{address},by decide⟩ = false →
    Proof.LibraryClient.linkedPrice j ⟨{address},by decide⟩
      {row["successFrame"]} {row["revertFrame"]} (some 0) = {remote["successFrame"]} ∧
    ({row["revertFrame"]} ≠ 0 → Proof.LibraryClient.linkedPrice j ⟨{address},by decide⟩
      {row["successFrame"]} {row["revertFrame"]} none = {remote["revertFrame"]})) ∧
  Proof.LibraryClient.Delivery target "{method}" ⟨{address},by decide⟩
    {code("library-runtime")} {data["selector"]} {local["successFrame"]} {local["revertFrame"]}
    {row["successFrame"]} {row["revertFrame"]}
    {code("inline-creation")} {code("inline-runtime")}
    {code("static-creation")} {code("static-runtime")}
    {local["creationIntrinsic"]} {local["deployment"]}
    {remote["creationIntrinsic"]} {remote["deployment"]}

def Delivery : Prop := {target}

def client := Proof.LibraryClient.project target (target.methods[{index}]'(by decide +kernel))
def exportABI : IO Unit := IO.println ("ABI " ++ ({report}).compress)
#eval exportABI
end Hence.Request
""", f"""import Expected
import Certificate

set_option maxRecDepth 32000
set_option maxHeartbeats 12000000
theorem Hence.Request.claim : Hence.Request.Claim := by
  refine ⟨{library_term},?_,⟨Hence.Certificates.{name}.row{index}, rfl, rfl, rfl, ?_,
    Hence.Certificates.{name}Remote.localPrice,
    Hence.Certificates.{name}Remote.price,
    Hence.Certificates.{name}Remote.paired⟩⟩
  · intro j h
    simp only [Hence.Proof.LibraryClient.linkedPrice, Hence.Proof.LibraryClient.access,
               h, Bool.false_eq_true, ite_false]
    decide +kernel
  · decide +kernel

theorem Hence.Request.delivered : Hence.Request.Delivery := {conclusion}

#print axioms Hence.Request.delivered
"""

def encode_plan(plan):
    return json.dumps(plan,indent=2,sort_keys=True)+"\n"


def compare(files, supplied, *, pending=()):
    if supplied is None:
        return
    if set(supplied) != {*files, *pending}:
        raise ValueError("Unexpected files or incomplete placement")
    for key, value in files.items():
        if supplied[key] != value:
            raise ValueError(f"Placement differs from reconstruction in {key}")


def paired(source, folder, method, address, plan, approved, supplied, *, property_request=None):
    """Build all three images privately. No proof text from a package reaches Lean."""
    import library_forward
    pinned = approved is not None
    if supplied is not None:
        mode = json.loads(supplied.get("placement.json", "null"), object_pairs_hook=verify.unique)
        if not isinstance(mode, dict) or mode.get("pinned") is not pinned:
            raise ValueError("Repeat the original --peer-package policy for this placement")
        if pinned:
            for key, value in approved.items():
                if key != "Certificate.lean" and supplied.get("library-" + key) != value:
                    raise ValueError(f"Placement and --peer-package differ in {key}")
    variant, lib = library_forward.reconstruct(source, folder, approved, None)
    files = package(source, method, address, folder, rebuilt=lib)
    legacy = pinned and lib["Certificate.lean"] != approved["Certificate.lean"]
    files["placement.json"] = encode_plan(dict(pinned=pinned, layout=variant, legacy=legacy))
    inventory = "placement"
    if plan is not None:
        files["plan.json"] = encode_plan(plan)
        inventory += "-create"
    if "routing" in json.loads(lib["meter.json"]):
        inventory += "-routing"
    compare(files, supplied, pending=("abi.json", "library-abi.json"))
    proposal, rule = files, None
    if property_request is not None:
        rule, model = property_request
        # Keep both packages intact. Only a locally regenerated proof is appended.
        head, body = model.split("\n", 1)
        proposal = {"Certificate.lean": head + "\n" + files["Certificate.lean"] + "\n" + body}
        inventory += "-property"
    goal = obligation(source, method, address, files, plan, both_abis=True, rule=rule)
    client, peer = json.loads(verify.replay(proposal, folder, *goal, inventory=inventory))
    files["abi.json"] = encode_plan(client)
    files["library-abi.json"] = encode_plan(peer)
    if pinned and approved["abi.json"] != files["library-abi.json"]:
        raise ValueError("Independent library ABI differs from --peer-package")
    compare(files, supplied)
    return files


def selection(method, address, sender, nonce, peer_package):
    import library_forward
    if method is None or (sender is None) == (address is None):
        raise ValueError("Placement requires --method and exactly one of --at or --sender")
    if sender is None:
        if nonce is not None:
            raise ValueError("--nonce requires --sender")
        address = address.lower()
        intent(method, address)
    return address, None if peer_package is None else library_forward.packet(peer_package)


def execute(args, path):
    """Strict Hence CLI. Keep the historical benchmark layout in main()."""
    import lake_build
    import library_forward
    placement = args.engine == "placement"
    allowed = {"command", "source", "package", "engine"}
    if placement:
        allowed.update(("method", "at", "sender", "nonce", "peer_package"))
    for key, value in vars(args).items():
        if key not in allowed and value is not None and value is not False:
            raise ValueError(f"--{key.replace('_', '-')} is incompatible with --engine {args.engine}")
    method, sender = getattr(args, "method", None), getattr(args, "sender", None)
    nonce, address = getattr(args, "nonce", None), getattr(args, "at", None)
    plan = supplied = approved = None
    if args.command != "explain":
        if placement:
            address, approved = selection(method, address, sender, nonce, args.peer_package)
        output = args.package
        if args.command == "verify":
            supplied = library_forward.packet(output)
        elif output.exists() or output.is_symlink():
            raise ValueError(f"output already exists at {output}. Use verify or choose a new path.")
    source = path.read_bytes().decode("utf-8")
    name = binary_source.name(source)
    formula.WORK.mkdir(exist_ok=True)
    modules = list(library_forward.LIBRARY_SUPPORT)
    if placement:
        modules.append("Hence.Proof.LibraryCreate")
    lake_build.build(*modules)
    with TemporaryDirectory(dir=formula.WORK) as tmp:
        folder = Path(tmp)
        if args.command == "explain":
            rows = library.plan(name, source, folder, compact=True)
            print(f"{name}  {args.engine}\nMethods  " + ", ".join(row.key for row in rows))
            if placement:
                print("Select --method with --at or --sender. Pin an approved library with --peer-package.")
            return
        if placement:
            if sender is not None:
                plan = derive(sender, nonce or 0)
                address = plan["library"]
            files = paired(source, folder, method, address, plan, approved, supplied)
        else:
            _, files = library_forward.reconstruct(source, folder, supplied, None)
            files["abi.json"] = verify.check(source, files, folder)
            if supplied is not None and supplied["abi.json"] != files["abi.json"]:
                raise ValueError("Library ABI differs from the independent specification")
    if args.command == "build":
        output.parent.mkdir(exist_ok=True, parents=True)
        with TemporaryDirectory(dir=output.parent) as tmp:
            target = Path(tmp) / "package"
            target.mkdir()
            for key, value in files.items():
                (target / key).write_text(value)
            target.rename(output)
    print(f"Verified  {output}")
    if placement:
        if approved is not None:
            print("Peer package matched.")
        if plan:
            print("Three CREATEs and call histories require vacant sites and funded deployments.")
        else:
            print(f"Linked execution requires the exact library runtime installed at {address}.")
        print("Same result for admitted calls with sufficient gas and depth. "
              "Only the linked client uses STATICCALL.")
        print(files["meter.json"].strip())


def artifacts(files, plan):
    rows = json.loads(files["library-meter.json"], object_pairs_hook=verify.unique)
    return {*({"plan.json"} if plan else set()), "Certificate.lean", "abi.json", "meter.json", "library-meter.json",
            *(kind+"-"+role+".hex" for kind in ["library","inline","static"]
              for role in ["creation","runtime"]),
            *("library-inline-"+name+".hex" for name in verify.library_order(rows))}


def read(root, plan):
    if root.is_symlink() or any(p.is_symlink() or not p.is_file() for p in root.iterdir()):
        raise ValueError("Expected regular files")
    files = {p.name:p.read_bytes().decode("utf-8") for p in root.iterdir()}
    if set(files) != artifacts(files, plan):
        raise ValueError("Unexpected files or incomplete placement")
    return files


def controls(source, method, address, files, folder, plan):
    cases = [(source, address, files), (source+"\n",address,files)]
    new = f"0x{int(address,16) ^ 16 if int(address,16)>31 else int(address,16)+1:040x}"
    info = json.loads(files["meter.json"])
    cases.append((source, new, {**files, "meter.json":json.dumps({**info,"target":new})}))
    for kind in ["library","inline","static"]:
        for role in ["runtime","creation"]:
            key = kind+"-"+role+".hex"
            code = bytearray.fromhex(files[key])
            if key == "static-runtime.hex":
                if code[54] != 0xfa:
                    raise ValueError("Expected STATICCALL at 54")
                code[54] = 0xf4
            else:
                code[len(code)//2] ^= 1
            cases.append((source,address,{**files,key:code.hex()}))
    for kind in ["inline","static"]:
        for field in ["deployment","successFrame","revertFrame"]:
            prices = json.loads(files["meter.json"])
            if prices[kind][field]:
                prices[kind][field] += 1
                cases.append((source,address,{**files,"meter.json":json.dumps(prices)}))
    if "x / y" in source:
        cases.append((source.replace("x / y","x + y"),address,files))
    blocks = ["import Request"]
    for j,(src,addr,data) in enumerate(cases):
        request = plan
        if plan is not None and addr != address:
            request = {**plan,"library":addr}
            data = {**data,"plan.json":encode_plan(request)}
        spec = obligation(src,method,addr,data,request)[0]
        goal = spec[spec.index("namespace Hence.Request"):spec.index("def client :=")]
        ns = f"Hence.Change{j}"
        goal = goal.replace("Hence.Request",ns)
        proof = "Hence.Request.delivered"
        assertion = f"example : Delivery := {proof}" if j == 0 else (
            f"example : True := by\n  fail_if_success have altered : Delivery := {proof}\n  trivial")
        blocks.append(f"{goal}\n{assertion}\nend {ns}\n")
    if plan is not None:
        for field in ["nonce", "inline", "static"]:
            changed = {**plan,field:(plan[field]+1 if field == "nonce" else address)}
            data = {**files,"plan.json":encode_plan(changed)}
            spec = obligation(source,method,address,data,changed)[0]
            ns = "Hence.Alter"+field
            goal = spec[spec.index("namespace Hence.Request"):spec.index("def client :=")]
            blocks.append(goal.replace("Hence.Request",ns) +
                          f"example : True := by\n  fail_if_success have altered : Delivery := {proof}\n"
                          f"  trivial\nend {ns}\n")
    path = folder / "Alterations.lean"
    path.write_text("\n".join(blocks))
    subprocess.run(["lean", "--trust=0", f"--root={folder}", path],
                   cwd=formula.ROOT, env=verify.environment(folder), check=True)
    print(f"Lean rejected {len(blocks)-2} altered placements")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--method", required=True)
    target = parser.add_mutually_exclusive_group(required=True)
    target.add_argument("--at", help="address with a certified library already installed")
    target.add_argument("--sender", help="derive and certify three CREATE addresses")
    parser.add_argument("--nonce", type=int)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--controls", action="store_true")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--verify", action="store_true", help="replay without generating candidates")
    args = parser.parse_args()
    root = args.output or formula.WORK / (args.source.stem+"-"+args.method)
    source = args.source.read_bytes().decode("utf-8")
    if args.at and args.nonce is not None:
        parser.error("--nonce requires --sender")
    subprocess.run(["lake","build","Hence.Proof.LibraryCreate","Hence.Proof.LibraryFast",
                    "Hence.Proof.Relocate","Hence.Proof.Average","Hence.Proof.Guarded",
                    "Hence.DSL.Json","Hence.DSL.BinarySource","Hence.IR.Formula"],
                   cwd=formula.ROOT, check=True)
    plan = derive(args.sender, args.nonce or 0) if args.sender else None
    address = plan["library"] if plan else args.at.lower()
    intent(args.method, address)
    formula.WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=formula.WORK) as tmp:
        folder = Path(tmp)
        if args.verify:
            files = read(root, plan)
        else:
            files = package(source,args.method,address,folder)
            if plan:
                files["plan.json"] = encode_plan(plan)
        goal = obligation(source,args.method,address,files,plan)
        abi = verify.replay(files,folder,*goal)
        if not args.verify:
            files["abi.json"] = abi
        if args.controls:
            controls(source,args.method,address,files,folder,plan)
        if args.check:
            if read(root, plan) != files:
                raise ValueError("Changed artifacts")
        elif not args.verify:
            if root.is_symlink() or (root.exists() and any(
                    p.is_symlink() or not p.is_file() or p.name not in files for p in root.iterdir())):
                raise ValueError("Expected an output directory for this placement only")
            root.mkdir(parents=True,exist_ok=True)
            for key,data in files.items():
                (root/key).write_text(data)
        print(files["meter.json"])
        hashes = {key:hashlib.sha256(value.encode()).hexdigest() for key,value in files.items()}
        print(f"Replayed {root.name}. SHA256 "+json.dumps(hashes,sort_keys=True))


if __name__ == "__main__":
    main()

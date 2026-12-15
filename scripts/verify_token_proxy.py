"""Reconstruct the ERC20 proxy statement from two requests, six images and placement."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

import fixed_supply as fixed
from verify_fixed import ALLOWED, ROOT, run, unique

SITES = ("first", "second", "proxy")
IMAGES = tuple(f"{s}.{k}.hex" for s in SITES for k in ("creation", "runtime"))
ROOTS = {"FormalEVM.Token.Fixed.Proxy.Lifetime.checked", "FormalEVM.Token.Fixed.Proxy.Lifetime.collision",
         "FormalEVM.ProxyDelivery.delivered", "FormalEVM.Token.Fixed.Proxy.Step.activation",
         "FormalEVM.Token.Fixed.Proxy.Step.changes", "FormalEVM.Token.Fixed.Proxy.separate"}


def address(s):
    if not isinstance(s, str) or not re.fullmatch(r"0x[0-9a-fA-F]{1,40}", s) or int(s, 16) <= 10:
        raise ValueError("Expected an ordinary 160-bit address")
    return int(s, 16)


def address_text(n):
    return f"0x{n:040x}"


def setup(folder):
    (folder / "TokenUpgrade").mkdir(exist_ok=True, parents=True)
    shutil.copyfile(ROOT / "lean-toolchain", folder / "lean-toolchain")
    (folder / "lakefile.toml").write_text(f"""name = "token-upgrade"
defaultTargets = ["TokenUpgrade"]

[[lean_lib]]
name = "TokenUpgrade"

[[require]]
name = "formal-evm"
path = {json.dumps(os.path.relpath(ROOT, folder))}
""")


def literal(folder, key):
    raw = (folder / key).read_bytes()
    if not re.fullmatch(rb'0x(?:[0-9a-f]{2})+\n', raw) or len(raw) > 98307:
        raise ValueError(f"Invalid {key}")
    return list(bytes.fromhex(raw[2:-1].decode("ascii")))


def expected(package, sources, sender, nonce, admin):
    one, two = sources
    for site, source in zip(SITES, sources):
        if len(source) > 4096 or (package / (site + ".fem")).read_bytes() != source:
            raise ValueError(f"Wrong {site} source")
    plan = json.loads((package / "plan.json").read_bytes(), object_pairs_hook=unique)
    fixed = {"sender": address_text(sender), "admin": address_text(admin), "nonce": nonce}
    if (type(nonce) is not int or not 0 <= nonce <= 2**64 - 4 or type(plan["nonce"]) is not int
            or fixed.items() - plan.items() or plan.keys() !=
            fixed.keys() | set(SITES) | {s + "Gas" for s in SITES}):
        raise ValueError("Unexpected origin, admin, nonce or plan fields")
    for site in (*SITES, "sender", "admin"):
        if address_text(address(plan[site])) != plan[site]:
            raise ValueError(f"Wrong {site} address")
    gas = [plan[s + "Gas"] for s in SITES]
    if any(type(g) is not int or not 0 < g < 2**64 for g in gas):
        raise ValueError("Wrong deployment fee")
    ai, ar, bi, br, pi, pr = [literal(package, k) for k in IMAGES]
    return f"""import FormalEVM.Token.ProxyScope
import FormalEVM.DSL.Json

namespace FormalEVM.ProxyDelivery
open Token.Fixed Token.Fixed.Proxy
set_option maxRecDepth 64000
set_option maxHeartbeats 24000000

def src : List Nat := {list(one)}
def dst : List Nat := {list(two)}
def shipment (u v : Version) : Shipment :=
  ⟨src, dst, u, v, ⟨{admin}, {plan["first"]}, {plan["second"]}, true⟩,
   {sender}, {nonce}, {plan["proxy"]},
   {ai}, {bi}, {pi}, {pr}, {gas[0]}, {gas[1]}, {gas[2]}⟩

def Required : Prop :=
  ∃ u v : Version, u.runtime = ({ar} : EVM.Bytes) ∧ v.runtime = ({br} : EVM.Bytes) ∧
    Checked (shipment u v) ∧ Lifetime (shipment u v)

#eval show IO Unit from do
  for raw in [src,dst] do
    match DSL.TokenSource.parse raw with
    | .ok c => IO.println ("ABI " ++ (DSL.abiJson c.abi).compress)
    | .error reason => throw (IO.userError reason)
end FormalEVM.ProxyDelivery
"""


def binding():
    return """import TokenUpgrade.Expected
import TokenUpgrade.Constructor

namespace FormalEVM.ProxyDelivery
set_option maxRecDepth 64000
set_option maxHeartbeats 24000000

theorem delivered : Required := by
  refine ⟨UpgradeFirst.Implementation.v, UpgradeSecond.Implementation.v, rfl, rfl, ?_⟩
  suffices h : Token.Fixed.Proxy.Checked
      (shipment UpgradeFirst.Implementation.v UpgradeSecond.Implementation.v) from ⟨h,h.lifetime⟩
  refine ⟨UpgradeFirst.Implementation.parsed, UpgradeSecond.Implementation.parsed,
    UpgradeFirst.Promotion.migration, UpgradeFirst.Implementation.bare,
    UpgradeSecond.Implementation.bare, UpgradeFirst.Promotion.boot, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try unfold EVM.Create.Sequence
  all_goals decide +kernel

end FormalEVM.ProxyDelivery
""" + "".join(f"#print axioms {r}\n" for r in sorted(ROOTS))


def version(p, alias):
    return (f'⟨⟨"{p.contract}", "{p.name}", "{p.symbol}", {p.decimals}, {p.supply}⟩, '
            f'{alias}.init, {alias}.code⟩')


def implementation(p, alias, init, paid):
    path = (ROOT / "FormalEVM/V1/Deployment.lean").read_text()
    proof = path[path.index("theorem creation"):path.index("theorem deployment")]
    proof = proof.replace("176", "170").replace("161", "155")
    return f"""import TokenUpgrade.Fixed{alias}.Bridge
import FormalEVM.Token.Boot

namespace FormalEVM.{alias}.Implementation
open EVM
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

def v : Token.Fixed.Version := {version(p, alias)}
def init : Bytes := {list(init[:18])} ++ code

{proof}
theorem bare : Token.Fixed.Bare v init {paid} :=
  Token.Fixed.bare creation (by decide +kernel)

theorem parsed : DSL.TokenSource.Translation DSL.Examples.{alias}.sourceBytes v.spec :=
  DSL.Examples.{alias}.translated

end FormalEVM.{alias}.Implementation
"""


def constructor(init, code):
    path = (ROOT / "FormalEVM/Token/Creation.lean").read_text()
    body = path[path.index("set_option maxRecDepth"):path.index("/-- Every representable cell")]
    costs = {"709": "123", "136": "21", "149": "34", "22021": "21906", "24121": "24006"}
    body = re.sub(r"\b(" + "|".join(costs) + r")\b", lambda m: costs[m[1]], body)
    return f"""import TokenUpgrade.UpgradeFirst
import TokenUpgrade.UpgradeSecond

namespace FormalEVM.UpgradeFirst.Promotion
open EVM DSL.Examples.UpgradeFirst
def code : Bytes := {list(code)}
def init : Bytes := {list(init[:97])} ++ code

{body}
open EVM.Deployment
set_option maxHeartbeats 3000000

theorem boot : Token.Fixed.Boot Implementation.v init code := by
  constructor
  · intro sender good caller
    apply (DSL.Examples.UpgradeFirst.deploy_iff caller).mpr
    rw [deployPlan,ite_eq_right good,deployed,ite_eq_right good]
    exact ⟨rfl,rfl⟩
  · intro sender addr value gas access
    dsimp only
    have small : init.length ≤ 49152 := by decide +kernel
    split
    next pay =>
      exact reversion small (attached ⟨[],value⟩ sender addr (initial addr access) pay) gas
    next free =>
      have np : value = 0 := by omega
      split
      next z =>
        subst sender
        exact reversion small (zero ⟨[],value⟩ addr (initial addr access) np) gas
      next good =>
        exact success small (by decide +kernel)
          (post := installed sender addr (initial addr access)) rfl
          (accepted ⟨[],value⟩ sender addr (initial addr access) np good rfl) gas

theorem migration :
    Token.Fixed.Migration Implementation.v UpgradeSecond.Implementation.v :=
  ⟨⟨rfl,rfl,by decide +kernel,by decide +kernel⟩,
    UpgradeFirst.conforms, UpgradeSecond.conforms⟩

end FormalEVM.UpgradeFirst.Promotion
"""


def reconstruct(package, target, sources):
    # The implementation proofs also reference a hypothetical stand-alone
    # constructor. Reconstruct it from the proxy's issuance prefix and each
    # candidate runtime. Neither stand-alone image enters the three CREATEs.
    proxy = bytes(literal(package, "proxy.creation.hex"))
    runtime = bytes(literal(package, "proxy.runtime.hex"))
    prefix = bytearray(proxy[:97])
    if len(prefix) != 97 or len(runtime) != 123:
        raise ValueError("Unexpected proxy layout")
    fixed.replace_push(prefix, 70, 2, 123, 709)
    plan = json.loads((package / "plan.json").read_bytes(), object_pairs_hook=unique)
    for site, alias, raw in zip(SITES, ("UpgradeFirst", "UpgradeSecond"), sources):
        source = raw.decode("ascii")
        code = bytes(literal(package, site + ".runtime.hex"))
        init = bytes(literal(package, site + ".creation.hex"))
        if len(code) != 709 or len(init) != 727:
            raise ValueError("Unexpected implementation layout")
        lib = fixed.library(target, source, alias=alias, candidate=(bytes(prefix) + code, code))
        for file in (target / lib).rglob("*.lean"):
            file.write_text(file.read_text().replace("import " + lib + ".",
                                                     "import TokenUpgrade." + lib + "."))
        (target / f"{alias}.lean").write_text(
            implementation(fixed.parse(source), alias, init, plan[site + "Gas"]))
    (target / "Constructor.lean").write_text(constructor(proxy, runtime))


def controls(folder, request, sender, nonce):
    base = request[request.index("def shipment"):request.index("#eval")]
    fields = ("first.creation", "second.creation", "proxy.creation",
              "proxy.runtime", "first.runtime", "second.runtime")
    mutants = {}
    for label, match in zip(fields, re.finditer(r"\[[0-9, ]+\]", base), strict=True):
        data = json.loads(match.group())
        data[0] ^= 1
        mutants[label] = base[:match.start()] + str(data) + base[match.end():]
    for name in ("src", "dst"):
        mutants[name] = base.replace(f"{name},", f"(0 :: {name}),")
    mutants["nonce"] = base.replace(f"{sender}, {nonce},", f"{sender}, {nonce ^ 1},")
    if base in mutants.values():
        raise ValueError("Missing substitution")
    lines = ["import TokenUpgrade", "namespace FormalEVM.ProxyDelivery", "open Token.Fixed Token.Fixed.Proxy",
             "set_option maxRecDepth 64000", "set_option maxHeartbeats 24000000", "example : Required := delivered"]
    wanted = {}
    for idx, (name, spec) in enumerate(mutants.items()):
        lines.extend(spec.replace("shipment", f"variant{idx}").replace("Required", f"Test{idx}").splitlines())
        lines.append(f"example : Test{idx} := delivered")
        wanted[len(lines)] = name
    lines.append("end FormalEVM.ProxyDelivery")
    path = folder / "TestRejected.lean"
    path.write_text("\n".join(lines)+"\n")
    try:
        check = subprocess.run(["lake", "env", "lean", "--trust=0", path.name], cwd=folder,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    finally:
        path.unlink()
    errors = re.findall(r"^TestRejected\.lean:(\d+):\d+: error: (.*)$", check.stdout, re.M)
    if check.returncode != 1 or errors != [(str(i), "Type mismatch") for i in wanted]:
        raise ValueError(f"Expected rejection of {wanted}, got {errors}\\n{check.stdout[:1000]}")
    print("Rejected substitutions for " + ", ".join(wanted.values()), flush=True)


def verify(package, folder, sources, sender, nonce, admin, create=False):
    request = expected(package, sources, sender, nonce, admin)
    setup(folder)
    target = folder / "TokenUpgrade"
    spec = target / "Expected.lean"
    spec.write_text(request)
    run(folder, "build", "TokenUpgrade.Expected")
    output = run(folder, "env", "lean", "--trust=0", str(spec.resolve()))
    abi, successor = [json.loads(s) for s in re.findall(r"^ABI (.*)$", output, re.M)]
    if abi != successor or any(row["name"] == "upgrade" for row in abi):
        raise ValueError("Incompatible proxy ABI")
    abi.append({"name": "upgrade", "inputs": [], "outputs": [],
                "type": "function", "stateMutability": "nonpayable"})
    encoded = (json.dumps(abi, indent=2) + "\n").encode()
    if create:
        (folder / "abi.json").write_bytes(encoded)
    elif (package / "abi.json").read_bytes() != encoded:
        raise ValueError("ABI differs from the two declarations and upgrade()")
    reconstruct(package, target, sources)
    main = folder / "TokenUpgrade.lean"
    main.write_text(binding())
    modules = {"TokenUpgrade"} | {
        ".".join(p.relative_to(folder).with_suffix("").parts) for p in target.rglob("*.lean")}
    if not create:
        for path in [main, *target.rglob("*.lean")]:
            if (package / path.relative_to(folder)).read_bytes() != path.read_bytes():
                raise ValueError(f"Altered proof template {path.name}")
    print(f"Checking {len(modules)} modules and six images", flush=True)
    run(folder, "build")
    output = run(folder, "env", "lean", "--trust=0", str(main.resolve()))
    axioms = dict(re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", output, re.M))
    if axioms.keys() != ROOTS or any(set(s.split(", ")) - ALLOWED for s in axioms.values()):
        raise ValueError("Unexpected axiom report\n" + output)
    print("Replaying token implementations, constructors and lifetime proof", flush=True)
    replay = run(folder, "env", "leanchecker", "-v", "TokenUpgrade")
    if sorted(re.findall(r"^replaying (\S+)$", replay, re.M)) != sorted(modules):
        raise ValueError("Incomplete replay\n" + replay)
    controls(folder, request, sender, nonce)
    receipt = {"axioms": {k: v.split(", ") for k, v in axioms.items()}, "modules": sorted(modules),
               "toolchain": (ROOT / "lean-toolchain").read_text().strip(),
               "sha256": {key: hashlib.sha256((package / key).read_bytes()).hexdigest()
                          for key in (*IMAGES, "plan.json", "first.fem", "second.fem", "abi.json")}}
    text = json.dumps(receipt, sort_keys=True, indent=2) + "\n"
    if create:
        (package / "manifest.json").write_text(text)
    elif (package / "manifest.json").read_text() != text:
        raise ValueError("Wrong proxy manifest")


def arguments(parser):
    parser.add_argument("first", type=Path)
    parser.add_argument("second", type=Path)
    parser.add_argument("--sender", type=address, required=True)
    parser.add_argument("--nonce", type=int, default=0)
    parser.add_argument("--admin", type=address)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    arguments(parser)
    parser.add_argument("package", type=Path)
    args = parser.parse_args()
    sources = [args.first.read_bytes(), args.second.read_bytes()]
    work = ROOT / ".work"
    work.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=work) as tmp:
        verify(args.package, Path(tmp), sources, args.sender, args.nonce, args.admin or args.sender)
    print("Verified ERC20 proxy and both source revisions")


if __name__ == "__main__":
    main()

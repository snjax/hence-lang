"""Specialize an account revision pair for three consecutive CREATE transactions."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, replace
import hashlib
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import account_upgrade as pair
import verify
import verify_cell


def parse_address(s):
    if not re.fullmatch(r"0x[0-9a-fA-F]{1,40}", s) or int(s, 16) <= 10:
        raise argparse.ArgumentTypeError("Expected a nonzero ordinary 160-bit address")
    return int(s, 16)


def text_address(a):
    return "0x" + a.to_bytes(20).hex()


@dataclass(frozen=True)
class Config:
    sender: int
    nonce: int
    admin: int
    first: int
    second: int
    proxy: int

    def __post_init__(self):
        if type(self.nonce) is not int or not 0 <= self.nonce <= (1 << 64) - 4:
            raise ValueError("Insufficient nonce space for three transactions")
        sites = (self.first, self.second, self.proxy)
        if (len(set(sites)) != 3 or self.sender in sites or self.admin in sites or
                any(type(a) is not int or not 10 < a < 2**160 for a in (*sites, self.sender, self.admin))):
            raise ValueError("Invalid CREATE or administrative address")

    @staticmethod
    def derive(sender, nonce=0, admin=None):
        proc = subprocess.run(["lake", "env", "lean", "--run", "scripts/ComputeCreate.lean",
                               str(sender), str(nonce)], cwd=verify.ROOT, capture_output=True, text=True)
        if proc.returncode or len(proc.stdout.splitlines()) != 3:
            raise ValueError(proc.stdout + proc.stderr)
        return Config(sender, nonce, sender if admin is None else admin, *map(int, proc.stdout.splitlines()))

    def runtime(self, wide=False):
        """The wide proxy bubbles success or revert payloads of up to 100 bytes."""
        return self.runtime_for(self.admin, self.first, self.second, wide)

    @staticmethod
    def runtime_for(admin, first, second, wide=False, *, gated=False):
        """Encode the runtime independently of the eventual deployer and proxy address."""
        if type(wide) is not bool or type(gated) is not bool:
            raise ValueError("Expected a boolean proxy mode")
        # Check the owner's transient lock before looking at *any* selector,
        # including upgrade(). Its implementation acquires this same lock.
        prefix = bytes.fromhex("5f5c605457") if gated else b""
        pc = len(prefix)
        width, failure = (100, 119) if wide else (32, 79)
        delta = (second - first) % 2**160
        return (prefix + bytes.fromhex("5f3560e01c63d55ec6971460") + bytes([83 + pc]) +
                bytes.fromhex("57365f5f3760") + bytes([width]) +
                bytes.fromhex("5f365f5f195473") + delta.to_bytes(20) +
                bytes.fromhex("0273") + first.to_bytes(20) +
                bytes.fromhex("015af41560") + bytes([failure + pc]) +
                bytes.fromhex("573d5ff35b5f5ffd5b3373") + admin.to_bytes(20) +
                bytes.fromhex("1415341760") + bytes([79 + pc]) + bytes.fromhex("5760015f195500") +
                (bytes.fromhex("5b3d5ffd") if wide else b""))

    def images(self):
        code = self.runtime()
        return bytes.fromhex("34600d5760778060115f395ff35b5f5ffd") + code, code


def cost(init, runtime):
    base = 53000 + 2 * ((len(init) + 31) // 32) + sum(4 if b == 0 else 16 for b in init)
    return base + 55 + 200 * len(runtime)


def placement(config, init, runtime, gas):
    s, a, b, c, admin = map(text_address, (config.sender, config.first, config.second,
                                           config.proxy, config.admin))
    return f"""import FormalEVM.EVM.CreateAddress
import FormalEVM.Proof.Account.Proxy.Code

namespace FormalEVM.AccountBundle
open World Proof.Account.Proxy

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

def route : Config := ⟨{admin}, {a}, {b}, false⟩
def creator : Address := {s}
def target : Address := {c}

def Placed : Prop :=
    EVM.Create.Sequence creator {config.nonce} route.first route.second target ∧
    10 < creator.val ∧ 10 < route.admin.val ∧
    route.admin ≠ route.first ∧ route.admin ≠ route.second ∧ route.admin ≠ target ∧
    route.creation = {list(init)} ∧ route.runtime = {list(runtime)} ∧
    EVM.Deployment.base route.creation + 55 + EVM.Deployment.deposit route.runtime = {gas}

theorem placement : Placed := by
  unfold Placed EVM.Create.Sequence
  decide +kernel

#print axioms FormalEVM.AccountBundle.placement
end FormalEVM.AccountBundle
"""


def compile_proof(folder, module, theorem, source):
    env = verify.environment(folder)
    path = folder / (module + ".lean")
    path.write_text(source)
    proc = subprocess.run(["lean", "--trust=0", f"--root={folder}", "-o",
                           path.with_suffix(".olean"), path], env=env, cwd=verify.ROOT,
                          capture_output=True, text=True)
    if proc.returncode:
        raise pair.Rejected(module, proc.stdout + proc.stderr)
    roots = re.findall(r"^'(\S+)' depends on axioms: \[([^\]]*)\]$", proc.stdout, re.M)
    if len(roots) != 1 or roots[0][0] != "FormalEVM.AccountBundle." + theorem or set(
            roots[0][1].split(", ")) - verify.ALLOWED:
        raise SystemExit("Missing root or unexpected axioms\n" + proc.stdout)
    check = subprocess.run(["leanchecker", "-v", module], env=env, cwd=verify.ROOT,
                           capture_output=True, text=True)
    if check.returncode or re.findall(r"^replaying (\S+)$", check.stdout, re.M) != [module]:
        raise SystemExit("Module replay failed\n" + check.stdout + check.stderr)
    print(proc.stdout.strip())


def manifest(config, first, second):
    init, runtime = config.images()
    abi = json.loads(first.package["abi.json"], object_pairs_hook=verify.unique)
    if abi != json.loads(second.package["abi.json"], object_pairs_hook=verify.unique):
        raise ValueError("Different implementation ABIs")
    entries = []
    files = {}
    for index, (name, place, package) in enumerate((
            ("First", config.first, first.package), ("Second", config.second, second.package),
            ("Proxy", config.proxy, {"creation.hex": init.hex(), "runtime.hex": runtime.hex()}))):
        addresses = {"role": name, "address": text_address(place), "nonce": config.nonce + index}
        addresses["gas"] = (cost(init, runtime) if index == 2 else
                            json.loads(package["meter.json"], object_pairs_hook=verify.unique)["deployment"])
        for stem in ("creation", "runtime"):
            raw = bytes.fromhex(package[stem + ".hex"].strip().removeprefix("0x"))
            files[name + "." + stem + ".hex"] = raw.hex() + "\n"
            addresses[stem] = hashlib.sha256(raw).hexdigest()
        entries.append(addresses)
    def encode(data):
        return json.dumps(data, indent=2, sort_keys=True) + "\n"
    files["Implementations.abi.json"] = encode(abi)
    files["Proxy.abi.json"] = encode(abi + [dict(name="upgrade", inputs=[], outputs=[],
                                                type="function", stateMutability="nonpayable")])
    files["plan.json"] = encode(dict(sender=text_address(config.sender), admin=text_address(config.admin),
                                     transactions=entries))
    return files


def plan(first, second, gas):
    a = "Proofs1." + verify_cell.contract(first.source)
    b = "Proofs2." + verify_cell.contract(second.source)
    return f"""import Placement
import Upgrade
import FormalEVM.Proof.Account.Proxy.Certified

namespace FormalEVM.AccountBundle
open Proof.Account World
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

abbrev first : Proxy.Setup := ⟨creator, Revision1.image.paid, []⟩
abbrev second : Proxy.Setup := ⟨creator, Revision2.image.paid, []⟩
abbrev third : Proxy.Setup := ⟨creator, {gas}, []⟩

def Deployed (slot u : String) (e : DSL.Expr) : Prop :=
  ∀ l, Proof.Account.vacant l route.first → Proof.Account.vacant l route.second →
    Proof.Account.vacant l target →
    ∃ j, Proxy.Flights route target Revision1.image.init Revision2.image.init l first second third j ∧
      (∀ k, j.ledger.state.current target k = 0) ∧
      Proxy.Lifetime route target Revision1.image.runtime Revision2.image.runtime slot u e
        Revision1.image.model Revision2.image.model j Proxy.origin

theorem prepared :
    Placed ∧ UpgradeClaim ∧
    (∀ i gas, EVM.run route.creation i gas = (Proof.boot route.runtime 55 i).settle gas) ∧
    EVM.methodID "upgrade()" = Proxy.selector ∧
    ∃ slot v u e g h, Pair Revision1.image Revision2.image slot v u e g h ∧
      Proxy.Certified route Revision1.image.model Revision2.image.model
        Revision1.image.init Revision1.image.runtime Revision2.image.init Revision2.image.runtime
        slot u e ∧ Deployed slot u e := by
  have clean : EVM.methodID ({a}.viewName ++ "(address)") ≠ Proxy.selector ∧
      EVM.methodID ({a}.updateName ++ "(uint256)") ≠ Proxy.selector := by
    rw [{a}.readID, {a}.updateID]
    decide +kernel
  have cert := Proxy.certify route Revision1.delivered.1 Revision2.delivered.1
    {a}.shape upgradedShape clean
  refine ⟨placement, upgradeChecked, Proxy.creation route, Proxy.abi,
    {a}.slot, {a}.viewName, {a}.updateName, {a}.method.result,
    {a}.guarded, {b}.guarded, ?_, cert, ?_⟩
  · exact Proof.Account.pair Revision1.delivered.1 Revision2.delivered.1
      {a}.shape upgradedShape
  · intro l aFree bFree cFree
    have sites : Proxy.Placement route target l :=
      ⟨by decide +kernel,by decide +kernel,by decide +kernel,cFree,aFree,bFree,
       by decide +kernel,by decide +kernel,by decide +kernel⟩
    obtain ⟨j,flights,ready,empty⟩ := Proxy.launchAll (slot := {a}.slot)
      (x := first) (y := second) (p := third)
      Revision1.delivered.1.deployment Revision2.delivered.1.deployment
      sites (by unfold Proxy.Setup.enough; decide +kernel)
      (by unfold Proxy.Setup.enough; decide +kernel) (by decide +kernel)
    exact ⟨j,flights,empty,cert.sound ready⟩

#print axioms FormalEVM.AccountBundle.prepared
end FormalEVM.AccountBundle
"""


def checked(config, first, second):
    verify.WORK.mkdir(exist_ok=True)
    files = manifest(config, first, second)
    init, runtime = (bytes.fromhex(files["Proxy." + key + ".hex"]) for key in ("creation", "runtime"))
    files["Placement.lean"] = placement(config, init, runtime, cost(init, runtime))
    files["Plan.lean"] = plan(first, second, cost(init, runtime))
    with TemporaryDirectory(dir=verify.WORK) as tmp:
        folder = Path(tmp)
        compile_proof(folder, "Placement", "placement", files["Placement.lean"])
        files.update(pair.prove(first, second, folder))
        compile_proof(folder, "Plan", "prepared", files["Plan.lean"])
    return files


def suite(first, second):
    config = Config.derive(0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266)
    init, code = config.images()
    gas = cost(init, code)
    cases = {
        "nonce": (replace(config, nonce=1), init, code, gas),
        "address": (replace(config, proxy=config.proxy ^ 1), init, code, gas),
        "admin": (replace(config, admin=config.admin ^ 1), init, code, gas),
        "creation": (config, init[:-1] + bytes([1]), code, gas),
        "runtime": (config, init, code[:-1] + bytes([1]), gas),
        "cost": (config, init, code, gas - 1),
    }

    def reject(label):
        with TemporaryDirectory(dir=verify.WORK) as tmp:
            try:
                compile_proof(Path(tmp), "Placement", "placement", placement(*cases[label]))
            except pair.Rejected as exc:
                if "decide" not in str(exc) or "false" not in str(exc):
                    raise
                return
        raise SystemExit(f"Admitted wrong {label}")

    result = checked(config, first, second)
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(reject, cases))
    print("Rejected mismatched CREATE plan or proxy bytes in all six controls")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("--first", type=Path, help="first package, default .work/<name>")
    parser.add_argument("--second", type=Path, help="second package, default .work/<name>")
    parser.add_argument("--sender", type=parse_address, required=True)
    parser.add_argument("--nonce", type=int, default=0)
    parser.add_argument("--admin", type=parse_address, help="defaults to sender")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--out", type=Path, help="new directory for deployment and proofs")
    mode.add_argument("--check", type=Path, help="rebuild and compare the given bundle")
    args = parser.parse_args()
    try:
        config = Config.derive(args.sender, args.nonce, args.admin)
        files = checked(config, pair.Input.read(args.before, args.first),
                        pair.Input.read(args.after, args.second))
    except pair.Rejected as error:
        raise SystemExit(f"Lean did not certify {error.module}\n{error}") from None
    except ValueError as error:
        parser.error(str(error))
    if args.out:
        pair.export(files, args.out)
    if args.check:
        pair.compare(files, args.check)
    print(files["plan.json"].rstrip())


if __name__ == "__main__":
    main()

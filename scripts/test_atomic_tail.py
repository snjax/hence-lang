"""Exercise Lean's CREATE tail checkers on real factory layouts and corruptions."""
import subprocess
import sys

import auto_entry
import lake_build
from verify_market import ROOT

sys.path.insert(0, str(ROOT))
from backend.atomic_factory import _deploy_gas, _setup_fee, build


MODULES = tuple("Hence.IR.Auto." + name for name in (
    "FactoryCreate", "CheckCreated", "SetupPayload", "EmptyReply", "WriteWord", "ReadBranch"))
SETUP = 0x66d38203


def images():
    # Expected compact CALL offset (None means a literal selector) and
    # whether the rejection arm lies inside the copied template.
    market = bytes.fromhex((ROOT / "backend/market.creation.hex").read_text())
    selector = SETUP.to_bytes(4, "big")
    arm = bytes.fromhex("5b5f5ffd")
    yield "market", market, False, None, False
    yield "compact", market, True, market.index(selector), True
    yield "push0", selector + bytes(32), True, 0, False
    # MSTORE offset 256 needs PUSH2, CALL offset 252 still fits PUSH1.
    yield "mixed", arm + bytes(248) + selector + bytes(32), True, 252, True
    # PUSH data cannot be a target. Both selectors below lack a full word
    # after them, but only the second actually expands CODECOPY's memory.
    yield "short", b"\x63" + arm + selector + bytes(31), True, 5, False
    yield "last", bytes(86) + selector, True, 86, False
    # A zero byte in PUSH2 0x0200 wins unless the store grows memory.
    repeated = bytes(300) + selector + bytes(208) + selector
    yield "zeroByte", repeated + bytes(32), True, 512, False
    yield "expensive", repeated, True, 300, False
    # The constructor can pay for PUSH2 when the six runtime jumps stay short.
    yield "bootWide", bytes(130) + arm, True, None, True
    yield "runtimeWide", bytes(200) + arm, True, None, False


CHECKS = """
namespace Hence.Request
open IR.Auto
def bytesOf (s : String) : EVM.Bytes := (s.splitOn " ").map fun v => v.toNat!.toUInt8
def flip (code : EVM.Bytes) (pc : Nat) := code.set pc ((code[pc]?.getD 0) ^^^ 1)

def probe (name : String) (init code boot : EVM.Bytes) (make : FactoryEntry.Site)
    (selector load readGas deploy setupCost : Nat)
    (sig : Nat) (expected : Option Nat) (shared : Bool) : IO Unit := do
  let check : String → Bool → IO Unit := fun label ok => do
    unless ok do throw (IO.userError (name ++ " failed " ++ label))
  let query := EVM.write 4 0x06f2bf62 ++ EVM.write 32 1234
  let read := fun image data => ReadWord.analyze image ⟨data,0⟩
  let bill := some (ReadWord.Charge.mk 1234 readGas)
  check "static coverage" (!World.Execution.Coverage.staticInput code query &&
    World.Execution.Coverage.staticRead code query)
  check "lookup" (read code query == bill && read code (query ++ [99]) == bill)
  let renamed := flip code selector
  check "renamed lookup" ((read renamed query).isNone && read renamed (flip query 0) == bill)
  check "key offset" (read (code.set 1 5) query == some ⟨1234*256,readGas⟩)
  check "short" (read code (query.take 35)).isNone
  check "dirty address" (read code (query.set 4 1)).isNone
  check "nonpayable" (ReadWord.analyze code ⟨query,1⟩).isNone
  check "create" (read code (EVM.write 4 0x1648f38e ++ query.drop 4)).isNone
  check "SLOAD" (read (code.set load 0x55) query).isNone
  check "bad reply" (read (flip code (load+1)) query).isNone
  let copyPC := GuardSlot.after code make.pc
  let created := CopyInit.after code copyPC + 1
  let second := CheckCreated.second code created
  let setup := CheckCreated.after code created
  let gasPC := SetupPayload.after code setup sig
  let reply := gasPC + 2
  let store := EmptyReply.after code reply
  let reject := GuardSlot.target code (created+2)
  let src := CopyInit.source code copyPC
  check "constructor" (CreateBoot.checked init code)
  check "deployment cost" (CreateBoot.price init code [] == deploy)
  check "payload cost" (SetupPayload.fee code setup boot sig == setupCost)
  check "guard" (GuardSlot.check code make.pc)
  check "init" (CopyInit.checked code copyPC boot)
  check "created" (CheckCreated.check code created)
  check "setup" (SetupPayload.checked code setup boot sig)
  check "reply" (EmptyReply.check code reply)
  check "write" (WriteWord.checked code store)
  check "arm sharing" (decide (src ≤ reject) == shared)
  check "selector reuse" (((code[setup]?.getD 0) == 0x81) == expected.isSome)
  check "offset" (SetupPayload.offset code setup == expected.getD 28)

  check "zero test" (!CheckCreated.check (flip code (created+1)) created)
  check "first destination" (!CheckCreated.check (flip code (second-2)) created)
  check "EXTCODESIZE" (!CheckCreated.check (code.set (second+1) 0x31) created)
  check "second destination" (!CheckCreated.check (flip code (setup-2)) created)
  check "rejection arm" (!CheckCreated.check (code.set (reject+3) 0xf3) created)
  check "wrong ABI" (!SetupPayload.checked code setup boot (sig+1))
  if let some off := expected then
    check "compact offset" (!SetupPayload.checked (flip code (setup+2)) setup boot sig)
    -- Keep CODECOPY consistent so that only the payload verifier catches this.
    let altered := flip code (src+off)
    let child := flip boot off
    check "altered copy" (CopyInit.checked altered copyPC child)
    check "embedded selector" (!SetupPayload.checked altered setup child sig)
  else
    check "literal selector" (!SetupPayload.checked (flip code (setup+1)) setup boot sig)
  check "CALL" (!SetupPayload.checked (code.set (gasPC+1) 0xfa) setup boot sig)
  check "RETURNDATASIZE" (!EmptyReply.check (code.set (reply+1) 0x36) reply)
  check "reply condition" (!EmptyReply.check (code.set (reply+2) 0x16) reply)
  check "third destination" (!EmptyReply.check (flip code (store-2)) reply)
  check "storage order" (!WriteWord.checked (code.set (store+1) 0x90) store)
  check "SSTORE" (!WriteWord.checked (code.set (store+2) 0x54) store)
  let ret := store + (if expected.isSome then 8 else 9)
  check "RETURN" (!WriteWord.checked (code.set ret 0xfd) store)
  IO.println ("ok " ++ name)
"""


def source(name, boot, compact, offset, shared):
    init, code = build(boot, compact=compact)
    deploy = _deploy_gas(init, code)
    setup = _setup_fee(len(boot), SETUP, offset)
    sites, _ = auto_entry.factory(code, 0x06f2bf62, 0x1648f38e)
    pc, cost = sites["create"]
    load, paid = sites["lookup"]
    read_gas = paid + auto_entry.read_fee(code, load)
    selector = code.index((0x06f2bf62).to_bytes(4, "big"))
    expected = "none" if offset is None else f"(some {offset})"
    return f"""
#eval probe "{name}" (bytesOf "{' '.join(map(str, init))}") (bytesOf "{' '.join(map(str, code))}")
  (bytesOf "{' '.join(map(str, boot))}") ⟨{pc},{cost}⟩ {selector} {load} {read_gas}
  {deploy} {setup} {SETUP} {expected} {str(shared).lower()}
"""


def main():
    lake_build.build(*MODULES, stdout=subprocess.DEVNULL)
    cases = list(images())
    imports = "".join(f"import {module}\n" for module in MODULES)
    batch = imports + CHECKS + "".join(source(*case) for case in cases)
    result = lake_build.run(ROOT, "env", "lean", "--trust=0", "--stdin", text=True,
                            input=batch, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode or result.stdout.splitlines() != ["ok " + case[0] for case in cases]:
        raise AssertionError(result.stdout[:2000])
    print(f"Checked {len(cases)} atomic factory tails and rejected altered branches, "
          "code checks, setup payloads, calls, replies, writes and returns")


if __name__ == "__main__":
    main()

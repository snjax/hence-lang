"""Check opcode coverage of repository runtimes, including the ThreePool Lean image."""
import argparse
import re
import sys

import lake_build
from verify_market import literal

MODULES = ("Hence.IR.Auto.FrameSupport", "Hence.ThreePool.Code")
LEAVES = {"backend/lp", "backend/token", "Hence/Upgrade/quota",
          "Hence/Upgrade/quota2", "Hence/Upgrade/quota3"}

CONTROLS = """
example : Coverage.accepts ThreePool.code = true := by native_decide
example : FrameSupport.accepts ThreePool.code = true := by native_decide
example : FrameSupport.localOnly ThreePool.code = false := by native_decide
example : FrameSupport.Covers ThreePool.code := FrameSupport.covers (by native_decide)

-- A strict scan still rejects payloads after a terminator. The block
-- policy must decode every instruction to find the next real JUMPDEST.
def blocks := InstructionScan.blocks (fun _ => Coverage.opcode)
def localBlocks := InstructionScan.blocks (fun _ => Coverage.localOpcode)
example : ([0,0x56,0xf3,0xfd,0xfe] : EVM.Bytes).all (fun stop =>
    (List.range 32).all fun n =>
      let op := (0x60+n).toUInt8
      let data := List.replicate n (0x5b : UInt8)
      let dead := [stop,0x41,op,0x5b] ++ data ++ [0xf1,0x41]
      let live := dead ++ [0x5b]
      !Coverage.accepts dead && localBlocks dead &&
      localBlocks (stop :: op :: data) &&
      EVM.jumpdests live == [dead.length] &&
      !blocks (live ++ [0x41]) &&
      !blocks (op :: stop :: data ++ [0x41]) &&
      ([0xf1,0xf4,0xfa] : EVM.Bytes).all fun call =>
        blocks (live ++ [call]) && !localBlocks (live ++ [call]) &&
        !blocks (live ++ [call,0x41])) = true := by native_decide
example : !FrameSupport.accepts [0x57,0x41] && !FrameSupport.accepts [0x41,0] &&
    FrameSupport.accepts [0x60,4,0x56,0x41,0x5b,0] &&
    !FrameSupport.accepts [0x60,4,0x56,0x00,0x5b,0x41] := by native_decide
example : Coverage.localOnly ThreePool.code = false := by native_decide
example : Coverage.accepts (0x41 :: ThreePool.code.tail) = false := by native_decide

-- No support for COINBASE or CREATE, even if hidden behind a STOP.
example : Coverage.accepts [0x41] = false := by native_decide
example : Coverage.accepts [0x00, 0xf0] = false := by native_decide

-- A call is allowed in the World profile. As PUSH data it is local, too.
example : ([0xf1, 0xf4, 0xfa] : EVM.Bytes).all (fun b =>
    Coverage.accepts [b] && !Coverage.localOnly [b] &&
    Coverage.localOnly [0x60, b]) = true := by native_decide

-- Distinguish the fake destination in the immediate from the real one.
-- Missing trailing bytes of PUSH are legal. The first byte *after* its
-- immediate is always scanned, even for PUSH32.
example : (List.range 32).all (fun n =>
    let op := (0x60+n).toUInt8
    let data := List.replicate n (0xfe : UInt8)
    let full := op :: 0x5b :: data
    Coverage.accepts (op :: data) &&
    Coverage.accepts (full ++ [0x5b]) &&
    EVM.jumpdests (full ++ [0x5b]) == [n+2] &&
    !Coverage.accepts (full ++ [0x41])) = true := by native_decide

-- The second policy constrains every entry into a JUMP or JUMPI.
namespace DirectControls
open World World.Execution
def check := InstructionScan.Direct.check (fun _ => Coverage.opcode)
def verifies := InstructionScan.Direct.verifies (fun _ => Coverage.opcode)

example : (List.range 32).all (fun n =>
    let op := (0x60+n).toUInt8
    let data := List.replicate (n+1) (0x5b : UInt8)
    let full := op :: data ++ [0,0x5b,0x41]
    let jumpTo := fun pc => op :: EVM.write (n+1) pc ++ [0x56,0x5b,0,0x5b,0x41]
    check full && ((List.range (n+3)).all fun k => !verifies full k) &&
      check (jumpTo (n+3)) && !check (jumpTo (n+5))) = true := by native_decide

-- A legal target followed by an unsupported instruction, entering a
-- dynamic jump via JUMPDEST, a taken edge, the fallthrough and a jump
-- after a call must all be covered. PUSH data cannot be a target.
example : ([ [0x60,4,0x56,0,0x5b,0x41], [0x5f,0x60,5,0x57,0,0x5b,0x41],
    [0x60,3,0x5b,0x56,0x5b,0x41], [0x60,3,0x56,0x5b,0x56,0,0x5b,0x41],
    [0x5b,0x5f,0x60,0,0x57,0x41,0,0x5b,0x41],
    [0x60,4,0x60,4,0x90,0x56,0x5b,0,0x5b,0x41],
    [0x60,0x5b,0x60,1,0x56,0x5b,0x41],
    [0x5f,0xf4,0x56,0,0x5b,0x41], [0x5f,0xfa,0x57,0,0x5b,0x41]
    ] : List EVM.Bytes).all (fun c => !FrameSupport.accepts c) = true := by native_decide
example : FrameSupport.localOnly [0x5f,0x60,6,0x57,0,0,0x5b,0,0x5b,0x41] &&
    ([0xf1,0xf4,0xfa] : EVM.Bytes).all (fun call =>
      let code := List.replicate 7 (0x5f : UInt8) ++ [call,0x60,11,0x56,0x5b,0,0x5b,0x41]
      check code && FrameSupport.accepts code && !FrameSupport.localOnly code &&
        !FrameSupport.accepts (List.replicate 7 (0x5f : UInt8) ++ [call,0x56,0,0x5b,0x41])) := by native_decide

-- An otherwise unsupported suffix remains visible to code reads.
def returnsBytes (code result : EVM.Bytes) : Bool :=
  let j : State := {ledger := {state := {}, code := fun _ => code}}
  let f : Frame := ⟨400,400,100,0,[],1000000,true⟩
  FrameSupport.localOnly code && !InstructionScan.blocks (fun _ => Coverage.localOpcode) code &&
    match run j f with
    | some a => a.exit == .returned result
    | none => false

example : returnsBytes [0x38,0x5f,0x52,0x60,32,0x5f,0xf3,0x5b,0x41] (EVM.write 32 9) &&
    returnsBytes [0x60,2,0x60,10,0x5f,0x39,0x60,2,0x5f,0xf3,0x5b,0x41] [0x5b,0x41] := by native_decide
end DirectControls
"""


def proxy_controls():
    """Compile with default metadata. A legal JUMPDEST in CBOR starts a rejected block."""
    sys.path.insert(0, str(lake_build.ROOT / "bench"))
    import toolchain

    toolchain.activate()
    _, runtime, _ = toolchain.compile_json("solc", "TokenProxy", {
        "evmVersion": "cancun", "viaIR": True, "optimizer": {"enabled": True, "runs": 200},
        "outputSelection": {"*": {"*": ["evm.bytecode.object", "evm.deployedBytecode.object",
                                          "evm.methodIdentifiers"]}},
    })
    code = bytes.fromhex(runtime)
    # Only the mutation oracle uses the CBOR length. The verifier gets all bytes.
    end = len(code) - 2 - int.from_bytes(code[-2:], "big")
    pcs, jumps = [], []
    pc, previous = 0, None
    while pc < end:
        op = code[pc]
        if op == 0x5b:
            pcs.append(pc)
        elif op in (0x56, 0x57):
            if previous is None or code[previous] != 0x60:
                raise ValueError("Expected a PUSH1 destination in proxy fixture")
            jumps.append(previous+1)
        previous = pc
        pc += 1 + (op-0x5f if 0x60 <= op <= 0x7f else 0)
    if pc != end or not pcs or not jumps or len(code) > 256:
        raise ValueError("Proxy fixture shape changed")
    return literal("proxy", "EVM.Bytes", code) + f"""
example : !InstructionScan.blocks (fun _ => Coverage.opcode) proxy &&
    FrameSupport.accepts proxy && !FrameSupport.localOnly proxy := by native_decide
example : ({jumps} : List Nat).all (fun i =>
    (List.range 256).all fun target =>
      let changed := proxy.set i target.toUInt8
      FrameSupport.accepts changed == ({pcs} : List Nat).contains target) = true := by native_decide
"""


def runtimes():
    for folder in ("backend", "Hence/Upgrade"):
        files = sorted((lake_build.ROOT / folder).glob("*.runtime.hex"))
        if not files:
            raise ValueError(f"No runtime fixtures in {folder}")
        for path in files:
            data = bytes.fromhex(path.read_text(encoding="ascii").strip().removeprefix("0x"))
            if not data:
                raise ValueError(f"Empty runtime in {path}")
            yield f"{folder}/{path.name.removesuffix('.runtime.hex')}", data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solc", action="store_true", help="also compile and mutate the pinned solc proxy")
    args = parser.parse_args()
    lake_build.build(*MODULES)
    images = dict(runtimes())
    if missing := LEAVES - images.keys():
        raise ValueError(f"Missing leaf runtimes {sorted(missing)}")
    source = ["import Lean.Elab.BuiltinNotation", *(f"import {module}" for module in MODULES),
              "open Hence Hence.World.Execution Hence.IR.Auto", "set_option maxRecDepth 16000"]
    for i, (path, code) in enumerate(images.items()):
        key = f"runtime{i}_" + re.sub(r"[^a-zA-Z0-9_]", "_", path)
        source.append(literal(key, "EVM.Bytes", code))
        source.append(f"example : Coverage.accepts {key} = true := by native_decide")
        source.append(f"example : FrameSupport.accepts {key} = true := by native_decide")
        if path in LEAVES:
            source.append(f"example : FrameSupport.localOnly {key} = true := by native_decide")
            source.append(f"example : Coverage.localOnly {key} = true := by native_decide")
    source.append(CONTROLS)
    if args.solc:
        source.append(proxy_controls())
    lake_build.run(lake_build.ROOT, "env", "lean", "--trust=0", "--stdin",
                   input="\n".join(source), text=True, check=True)
    print(f"Checked {len(images)} runtimes ({len(LEAVES)} leaves), ThreePool, PUSH1–32 and closed prefixes" +
          (", including solc TokenProxy target mutations" if args.solc else ""))


if __name__ == "__main__":
    main()

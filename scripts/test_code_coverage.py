"""Check opcode coverage of repository runtimes, including the ThreePool Lean image."""
import argparse
import json
import re
import sys
from itertools import islice
from pathlib import Path
from tempfile import TemporaryDirectory

import lake_build
from verify_market import literal

MODULES = ("Hence.IR.Auto.CallTargets", "Hence.ThreePool.Code", "Hence.World.CodeEmpty",
           "Hence.World.CodeFixed")
LEAVES = {"backend/lp", "backend/token", "Hence/Upgrade/quota",
          "Hence/Upgrade/quota2", "Hence/Upgrade/quota3"}

CONTROLS = """
example : Coverage.accepts ThreePool.code = true := by native_decide
example : FrameSupport.accepts ThreePool.code = true := by native_decide
example : FrameSupport.localOnly ThreePool.code = false := by native_decide
example : FrameSupport.Covers ThreePool.code := FrameSupport.covers (by native_decide)

-- A CALL to CALLER is skipped for every value when the OR mask is
-- nonzero. With a zero mask it is reachable at value zero.
def guardedCall (mask : UInt8) : EVM.Bytes :=
  [0x60,mask,0x34,0x17,0x60,16,0x57,0x5f,0x5f,0x5f,0x5f,0x5f,0x33,0x5a,0xf1,0x00,
   0x5b,0x5f,0x5f,0xfd]

example : Coverage.localOnly (guardedCall 1) = false := by decide
example : Coverage.emptyInput (guardedCall 1) = true := by decide
example : Coverage.emptyInput (guardedCall 0) = false := by decide
example : Coverage.emptyInput ((guardedCall 1).set 3 0x16) = false := by decide
example : Coverage.emptyInput ((guardedCall 1).set 17 0xf1) = false := by decide
-- A known false condition falls through. A known true one reaches CALL.
example : Coverage.emptyInput [0x36,0x60,5,0x57,0x00,0x5b,0xf1] = true := by decide
example : Coverage.emptyInput [0x60,1,0x60,6,0x57,0x00,0x5b,0xf1] = false := by decide
-- The search limit may reject a longer proof. It cannot certify a prefix.
example : EVM.EmptyInput.walk (guardedCall 1) 8 0 [] = false := by decide
example : EVM.EmptyInput.walk (guardedCall 1) 9 0 [] = true := by decide

-- A STATICCALL with known calldata skips a dynamic call. The same
-- bytecode cannot be certified for empty calldata or a mutated branch.
def guardedRead : EVM.Bytes := [0x36,0x60,6,0x57,0xf1,0x00,0x5b,0x5f,0x5f,0xfd]
example : Coverage.staticInput guardedRead [0] = true := by decide
example : Coverage.staticInput guardedRead [] = false := by decide
example : Coverage.staticInput (guardedRead.set 9 0xf1) [0] = false := by decide
example : EVM.fixedBill guardedRead ⟨[0],0⟩ = some ⟨20,true,[]⟩ := by decide
-- The fallback never certifies a prefix or expands unbounded memory.
example : EVM.fixedBill [0x5b,0x5f,0x56] ⟨[],0⟩ = none := by native_decide
example : EVM.fixedBill [0x61,0x10,0x00,0x51,0x00] ⟨[],0⟩ = none := by decide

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

namespace TargetControls
open World World.Execution

def pair (code : Bytes) : List (Address × Bytes) := [(400,code),(66,[0])]
def valid (code : Bytes) := CallTargets.closed (pair code)
def args (op : UInt8) : Bytes := List.replicate (if op == 0xf1 then 5 else 4) 0x5f
def invoke (op : UInt8) (dest : Bytes) := args op ++ dest ++ [0x5b,0x5a,op]

-- Every opcode can enter another frame and resume. Neither a prior call
-- returning nor a refused call can hide an unsafe second destination.
example : ([0xf1,0xf4,0xfa] : Bytes).all (fun op =>
    let a := invoke op [0x60,66,0x80,0x50]
    let high := [0x7f] ++ List.replicate 12 0xff ++ List.replicate 19 0 ++ [66]
    !Coverage.Direct.closed (pair a) && valid a &&
      valid (a ++ invoke op high) && valid (a ++ invoke op [0x60,11,0x60,6,0x02]) &&
      !valid (a ++ invoke op [0x33]) && !valid (a ++ invoke op [0x5f,0x35]) &&
      !valid (a ++ invoke op [0x60,67]) &&
      !valid (a ++ [0x41]) && !valid (invoke op [0x60,66,0x33,0x56])) = true := by native_decide

-- Select one of two implementations using a flag, multiplication and
-- addition, with both outcomes possible for arbitrary storage.
def selectCode (cmp : UInt8) : Bytes :=
  invoke 0xf4 ([0x5f,0x54] ++ (if cmp == 0x15 then [] else [0x60,1]) ++
    [cmp,0x60,2,0x02,0x60,66,0x01])

example : ([0x10,0x11,0x12,0x13,0x14,0x15] : Bytes).all (fun cmp =>
    let c := selectCode cmp
    CallTargets.closed ((68,[0]) :: pair c) &&
      !valid c && !CallTargets.closed [(400,c),(68,[0])] &&
      !CallTargets.closed ((68,[0x41]) :: pair c)) = true := by native_decide

-- The carry out of bit 255 is dropped. A table cannot smuggle in any
-- precompile even when it is given an empty image.
example : valid (invoke 0xfa ([0x7f] ++ List.replicate 32 0xff ++ [0x60,67,0x01])) &&
    !CallTargets.closed ((66,[]) :: pair [0]) &&
    (List.range 10).all (fun i =>
      let c := invoke 0xf4 [0x60,(i+1).toUInt8]
      !valid c && !CallTargets.closed ((Fin.ofNat _ (i+1),[]) :: pair c)) := by native_decide

-- The graph covers paths beyond the short walk, repeated flags and
-- backward jumps. Unbounded abstract stack growth must fail closed.
def padded (n : Nat) := List.replicate n 0x5b ++ invoke 0xf4 [0x60,66] ++ [0]
def flags (n : Nat) := [0x33] ++ List.replicate n 0x15 ++ invoke 0xf4 [0x60,66]
example : valid (padded 55) && valid (padded 56) && valid (flags 8) && valid (flags 9) &&
    valid ([0x5b,0x33,0x5f,0x57] ++ invoke 0xf4 [0x60,66]) &&
    !valid ([0x5b,0x5f,0x33,0x5f,0x57] ++ invoke 0xf4 [0x60,66]) := by native_decide

-- A single loop PC has two possible targets. Dropping either, replacing
-- it with caller / calldata / arbitrary storage, or treating a returned
-- status as an address would leave live paths unchecked.
def loop : Bytes := [0x60,30,0x34,0x60,12,0x57,0x50,0x60,40,0x60,12,0x56,
  0x5b,0x5f,0x5f,0x5f,0x5f,0x84,0x5a,0xf4,0x50,0x60,12,0x56]
def targets (c : Bytes) := CallTargets.closed [(400,c),(30,[0]),(40,[0])]
example : targets loop = true := by decide +kernel
example : !CallTargets.closed [(400,loop),(30,[0])] &&
    !CallTargets.closed [(400,loop),(40,[0])] &&
    !targets ((loop.set 7 0x33).set 8 0x5b) &&
    !targets ((loop.set 7 0x5f).set 8 0x35) &&
    !targets ((loop.set 7 0x5f).set 8 0x54) &&
    !targets (loop.set 20 0x90) := by native_decide
-- A packed jump or address table has an arbitrary input index. Reject
-- one unsupported entry anywhere in a 32-byte word and an unbounded index.
def lookup (m n : UInt8) : Bytes :=
  invoke 0xf4 [0x61,30,n,0x33,0x60,m,0x16,0x60,30,1,0x1a]
def full (m : UInt8) (data : Bytes) : Bytes :=
  invoke 0xf4 ([0x7f] ++ data ++ [0x5f,0x35,0x60,m,0x16,0x1a])
example : targets (lookup 1 40) && !targets (lookup 1 41) && !targets (lookup 3 40) &&
    targets (lookup 0 41) := by native_decide
example : let data := List.replicate 32 (30 : UInt8)
          targets (full 31 data) && !targets (full 32 data) &&
          (List.range 32).all fun i => !targets (full 31 (data.set i 41)) := by native_decide

-- Read literals from the exact runtime, using both PUSH0 and PUSH1
-- offsets. Test partial overwrites at byte 31, a loop, an unknown source,
-- stale knowledge across a child and consecutive copies at one offset.
def literal (dst middle : Bytes) (n : UInt8 := 32) (word : Nat := 30) : Bytes :=
  let src := 14 + dst.length + middle.length
  [0x5f,0x5f,0x5f,0x5f,0x60,n,0x60,src.toUInt8] ++ dst ++ [0x39] ++ middle ++
    [0x51,0x5b,0x5a,0xf4,0] ++ EVM.write 32 word
example : targets (literal [0x5f] [0x5f]) && targets (literal [0x60,128] [0x60,128]) &&
    !targets (literal [0x5f] [0x5f] 32 41) && !targets (literal [0x5f] [0x5f] 31) &&
    !targets (literal [0x33] [0x5f]) && !targets (literal [0x5f] [0x33]) &&
    !targets (literal [0x5f] [0x33,0x60,31,0x52,0x5f]) &&
    !targets (literal [0x5f] [0x60,1,0x5f,0x60,31,0x37,0x5f]) &&
    !targets (literal [0x5f] [0x5b,0x33,0x60,10,0x57,0x5f]) := by native_decide
example :
    !targets ((literal [0x5f] [0x5f]).set 6 0x33 |>.set 7 0x5b) &&
    !targets (literal [0x5f] [0x60,1]) &&
    !targets (literal [0x5f] [0x60,1,0x5f,0x60,31,0x5e,0x5f]) &&
    !targets (literal [0x5f] [0x33,0x33,0x52,0x5f]) &&
    !targets (literal [0x5f] [0x60,1,0x5f,0x5f,0x5f,0x60,30,0x5a,0xfa,0x50,0x5f]) &&
    !targets (literal [0x5f] [0x60,32,0x60,54,0x5f,0x39,0x5f] ++ EVM.write 32 41)
    := by native_decide

-- Four independent, aligned words and an unaligned scratch word. A
-- one-byte overlap in either direction destroys the old fact. Memory
-- after any kind of call is unknown, including a refused child.
def scratch (mid : Bytes) (offset : UInt8 := 32) : Bytes :=
  invoke 0xf4 ([0x60,30,0x60,offset,0x52] ++ mid ++ [0x60,offset,0x51])
def spill (v off : UInt8) : Bytes := [0x60,v,0x60,off,0x52]
def resident := spill 40 64 ++ spill 40 96 ++ spill 40 128
example : targets (scratch []) && targets (scratch [] 17) &&
    targets (scratch ([0x33,0x5f,0x52] ++ resident)) &&
    !targets (scratch (resident ++ spill 40 160)) &&
    (List.range 63).all (fun i => !targets (scratch [0x33,0x60,(i+1).toUInt8,0x52])) &&
    !targets (scratch [0x33,0x33,0x52]) && !targets (scratch [0x60,30,0x33,0x52]) &&
    !targets (scratch [0x5f,0x35,0x60,32,0x52]) && !targets (scratch (spill 41 32)) &&
    !targets (scratch [0x60,1,0x5f,0x60,63,0x5e]) &&
    !targets (scratch [0x60,1,0x5f,0x60,63,0x37]) &&
    ([0xf1,0xf4,0xfa] : Bytes).all fun op =>
      !targets (scratch ([0x60,32,0x60,32] ++ (args op).drop 2 ++ [0x60,30,0x5a,op,0x50])) := by native_decide

-- The first visit sees address 30, then falls through with flag 0.
-- The second visit has flag 1 and uses the newly stored word.
def back (source : Bytes) : Bytes :=
  spill 30 32 ++ [0x5f,0x5b,0x60,20,0x57] ++ source ++
    [0x60,32,0x52,0x60,1,0x60,6,0x56,0x5b] ++ invoke 0xf4 [0x60,32,0x51]
example : targets (back [0x60,40]) &&
    !targets (back [0x5f,0x35]) && !targets (back [0x5f,0x54]) := by native_decide

-- A known LT controls JUMPI. SHL follows EVM semantics even at the
-- full-word shift boundary. The other branch contains an unknown call.
def compare (rhs : Bytes) : Bytes :=
  [0x60,2] ++ rhs ++ [0x10,0x60,16,0x57] ++ invoke 0xf4 [0x33] ++ [0x5b] ++
    invoke 0xf4 [0x60,15,0x60,1,0x1b]
example : targets (compare [0x60,1]) && !targets (compare [0x60,2]) &&
    !targets (compare [0x5f,0x35]) &&
    targets (invoke 0xf4 [0x60,3,0x61,1,0,0x1b,0x60,30,1]) &&
    !targets (invoke 0xf4 [0x60,3,0x60,1,0x1b,0x60,30,1]) := by native_decide

-- Each AND has 32 possible outputs. Recovering a literal address at the
-- end never justifies accepting a truncated prefix of the state graph.
def branching (n : Nat) : Bytes :=
  (List.replicate 32 [0x5f,0x50]).flatten ++
    (List.replicate n [0x33,0x60,31,0x16]).flatten ++ invoke 0xf4 [0x60,30]
example : targets (branching 2) && !targets (branching 4) := by native_decide

-- Both the return PC and an offset are live at the first join. After
-- return the ADD selects the target. Padding forces graph analysis.
def offsetCode (delta : Bytes) : Bytes :=
  (List.replicate 32 [0x5f,0x50]).flatten ++ args 0xf4 ++ delta ++
    [0x60,80,0x60,75,0x56,0x5b,0x60,30,0x90,0x56,0x5b,1,0x5a,0xf4,0]
example : targets (offsetCode [0x60,10]) && targets (offsetCode [0x60,0]) &&
    !targets (offsetCode [0x60,11]) && !targets (offsetCode [0x5f,0x35]) &&
    !targets (offsetCode [0x5f,0x54]) := by native_decide

-- Forgetting a live counter at an unrelated join keeps the graph finite.
def counting : Bytes := [0x5f,0x5b,0x60,1,0x01,0x33,0x60,1,0x57,0x50] ++
  invoke 0xf4 [0x60,30] ++ [0]
example : targets counting := by native_decide
end TargetControls
"""


def with_metadata(toolchain, name):
    _, runtime, _ = toolchain.compile_json("solc", name, {
        "evmVersion": "cancun", "viaIR": True, "optimizer": {"enabled": True, "runs": 200},
        "outputSelection": {"*": {"*": ["evm.bytecode.object", "evm.deployedBytecode.object",
                                          "evm.methodIdentifiers"]}},
    })
    return bytes.fromhex(runtime)


def proxy_controls(toolchain, *, package=False):
    """Compile with default metadata. A legal JUMPDEST in CBOR starts a rejected block."""
    code = with_metadata(toolchain, "TokenProxy")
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
    # Exercise solc legacy/viaIR and Solar gas/size at four optimization
    # settings. builds() also supports a Lithe source where one exists.
    variants = [code]
    for _, (_, runtime, _) in islice(toolchain.builds("TokenProxy"), 16):
        variants.append(bytes.fromhex(runtime.removeprefix("0x")))
    if len(variants) != 17:
        raise ValueError("Missing TokenProxy compiler variants")
    tokens = [bytes.fromhex(rt.removeprefix("0x"))
              for _, (_, rt, _) in islice(toolchain.builds("FixedToken"), 3)]
    if package:
        deployment("Proxy", tokens[0], tokens[2], code)
    samples = literal("impl1", "EVM.Bytes", tokens[0]) + literal("impl2", "EVM.Bytes", tokens[2])
    names = ["proxy"]
    for i, data in enumerate(variants[1:]):
        names.append(f"proxy{i}")
        samples += literal(names[-1], "EVM.Bytes", data)
    samples += """
namespace ProxyControls
open World World.Execution
def first : Address := 0x5fbdb2315678afecb367f032d93f642f64180aa3
def second : Address := 0xe7f1725e7734ce288f8367e1bb143e90bb3f0512
def table (c : Bytes) := [(400,c),(first,impl1),(second,impl2)]
def covers (c : Bytes) :=
  !Coverage.Direct.closed (table c) && CallTargets.closed (table c) &&
    !CallTargets.closed [(400,c),(first,impl1)] &&
    !CallTargets.closed [(400,c),(second,impl2)]

example {j : State} {f : Frame} (installed : Coverage.Direct.Installed (table proxy) j)
    (root : f.codeAt ∈ (table proxy).map Prod.fst) : ∃ a, run j f = some a :=
  CallTargets.total (table:=table proxy) (by native_decide) installed root
"""
    samples += f"example : [{','.join(names)}].all covers = true := by native_decide\n"
    samples += "end ProxyControls\n"
    return literal("proxy", "EVM.Bytes", code) + samples + f"""
example : !InstructionScan.blocks (fun _ => Coverage.opcode) proxy &&
    FrameSupport.accepts proxy && !FrameSupport.localOnly proxy := by native_decide
example : ({jumps} : List Nat).all (fun i =>
    (List.range 256).all fun target =>
      let changed := proxy.set i target.toUInt8
      FrameSupport.accepts changed == ({pcs} : List Nat).contains target) = true := by native_decide
"""


def deployment(contract, first, second, runtime, *, trust=None):
    """Prove the actual network from three copying constructors."""
    import bundle

    bundle.build()
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        items = []
        for name, image in (("First", first), ("Second", second), (contract, runtime)):
            path = folder / f"{name}.hex"
            path.write_text(image.hex())
            items.append(dict(name=name, runtime=path.name))
        manifest = folder / "spec.json"
        spec = dict(sender="0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266", nonce=0, items=items)
        manifest.write_text(json.dumps(spec))
        out = folder / "output"
        plan = bundle.generate(manifest, out, trust=trust)
        assert plan["closed"] and not plan["links"]
        assert "CallTargets.execute" in (out / "BundleRequest.lean").read_text()
        assert bundle.generate(manifest, out, check=True, trust=trust) == plan
        print(f"Replayed {contract} and two token images, {plan['total']} gas for copying constructors")


def pool_controls(toolchain):
    """Use all pinned settings, then relink a pool at full CREATE addresses."""
    from test_bundle import FIRST, SECOND

    tokens = [bytes.fromhex(rt.removeprefix("0x"))
              for _, (_, rt, _) in islice(toolchain.builds("FixedToken"), 3)]
    lines = ["namespace PoolControls", "open World World.Execution"]
    for i, token in enumerate(tokens):
        lines.append(literal(f"token{i}", "EVM.Bytes", token))
    for name, peers in (("V1", 2), ("Stable", 3)):
        variants = {label: bytes.fromhex(rt.removeprefix("0x"))
                    for label, (_, rt, _) in toolchain.builds(name)}
        variants["metadata"] = with_metadata(toolchain, name)
        if len(variants) != 18 or "lithe/prague" not in variants:
            raise ValueError(f"Unexpected {name} compiler matrix")
        table = f"table{name}"
        rows = [f"({30+10*i}, token{i})" for i in range(peers)]
        lines.append(f"def {table} (c : Bytes) : List (Address × Bytes) := [(400,c),{','.join(rows)}]")
        for i, (label, image) in enumerate(variants.items()):
            key = f"{name}_{i}"
            lines.append(literal(key, "EVM.Bytes", image))
            lines.append(f"-- {name} {label}")
            lines.append(f"example : CallTargets.closed ({table} {key}) = true := by native_decide")
            if label in {"solc/viaIR/200", "lithe/prague"}:
                for peer in rows:
                    missing = ",".join(row for row in rows if row != peer)
                    lines.append(f"example : CallTargets.closed [(400,{key}),{missing}] = false := by native_decide")
                lines.append(f"""
example {{j : State}} {{f : Frame}} (installed : Coverage.Direct.Installed ({table} {key}) j)
    (root : f.codeAt ∈ ({table} {key}).map Prod.fst) : ∃ a, run j f = some a :=
  CallTargets.total (table:={table} {key}) (by native_decide) installed root""")
    # Link before optimization. A 160-bit literal changes the generated
    # control flow. In the one-run solc builds it can live in a data section.
    import bundle
    from test_bundle import SENDER

    bundle.build()
    addresses = [bundle.address(n) for n in bundle.derive(int(SENDER, 16), 0, 4)]
    assert addresses[:2] == [FIRST, SECOND]
    for name, peers in (("V1", 2), ("Stable", 3)):
        source = (toolchain.HERE / f"{name}.sol").read_text()
        lithe = (toolchain.HERE / f"{name}.lithe").read_text()
        for i in range(peers):
            lithe = lithe.replace(f"0x{30+10*i:040x}", addresses[i].lower())
            source = source.replace(f"address({30+10*i})", f"address(0x00{addresses[i][2:]})")
        rows = [f"({addresses[i]},token{i})" for i in range(peers)]
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            (folder / f"{name}.sol").write_text(source)
            (folder / f"{name}.lithe").write_text(lithe)
            variants = list(toolchain.builds(name, folder))
        if len(variants) != 17 or variants[-1][0] != "lithe/prague":
            raise ValueError(f"Missing {name} compiler variants after linking")
        for i, (label, (_, runtime, _)) in enumerate(variants):
            key = f"linked{name}_{i}"
            image = bytes.fromhex(runtime.removeprefix("0x"))
            lines.append(literal(key, "EVM.Bytes", image))
            lines.append(f"-- {name} at CREATE addresses, {label}")
            table = f"[({addresses[peers]},{key}),{','.join(rows)}]"
            lines.append(f"example : CallTargets.closed {table} = true := by native_decide")
            if label in {"solc/viaIR/1", "solar/gas/1", "lithe/prague"}:
                for peer in rows:
                    missing = ",".join(row for row in rows if row != peer)
                    lines.append(f"example : CallTargets.closed [({addresses[peers]},{key}),{missing}] = false := by native_decide")
                if name == "V1" and label == "solc/viaIR/1":
                    deployment("V1", tokens[0], tokens[2], image, trust="native")
    lines.append("end PoolControls")
    return "\n".join(lines)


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
    parser.add_argument("--solc", action="store_true", help="also check solc/Solar proxy networks and mutate solc jumps")
    parser.add_argument("--bundle", action="store_true",
                        help="also prove and independently replay a three-image proxy deployment (includes --solc)")
    parser.add_argument("--pools", action="store_true",
                        help="check 70 V1/Stable images and replay a V1 deployment with native runtime coverage")
    args = parser.parse_args()
    with_proxy = args.solc or args.bundle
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
    if with_proxy or args.pools:
        sys.path.insert(0, str(lake_build.ROOT / "bench"))
        import toolchain

        toolchain.activate()
        if with_proxy:
            source.append(proxy_controls(toolchain, package=args.bundle))
        if args.pools:
            source.append(pool_controls(toolchain))
    lake_build.run(lake_build.ROOT, "env", "lean", "--trust=0", "--stdin",
                   input="\n".join(source), text=True, check=True)
    print(f"Checked {len(images)} runtimes ({len(LEAVES)} leaves), ThreePool, PUSH1–32 and closed prefixes" +
          (", 17 solc/Solar proxy networks and solc jump mutations" if with_proxy else "") +
          (", 36/36 benchmark and 34/34 CREATE-address V1/Stable networks accepted" if args.pools else ""))


if __name__ == "__main__":
    main()

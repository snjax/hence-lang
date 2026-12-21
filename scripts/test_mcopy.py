"""Test Cancun memory copies, optionally against Anvil and deployed solc tokens."""
import argparse
import sys

import lake_build
from verify_market import literal

MAX = 2**256 - 1
MEMORY = bytes(range(32))
COPIES = [(dst, src, size)
          for dst, src in [(0, 0), (0, 1), (1, 0), (3, 4), (4, 3), (31, 0), (0, 31),
                           (31, 32), (32, 31), (33, 0), (0, 33), (704, 0), (0, 704)]
          for size in (0, 1, 8, 31, 32, 33, 65)] + [(MAX, MAX, 0), (MAX, 0, 0), (0, MAX, 0)]
FAULTS = [[MAX, 0, 1], [0, MAX, 1], [0, 0, MAX], [0, 0, 2**255], [], [0], [0, 0]]
MODULES = ("Hence.IR.Auto.FrameSupport", "Hence.IR.Auto.FrameAbort")


def expected(dst, src, size):
    # One initialized word. The first quadratic increment occurs at 23 words.
    words = max(1, (max(dst, src) + size + 31) // 32) if size else 1
    memory = bytearray(MEMORY.ljust(32 * words, b"\0"))
    if size:
        memory[dst:dst+size] = memory[src:src+size]
    fee = 3 + 3 * ((size + 31) // 32) + 3 * (words - 1) + words**2 // 512
    return memory, fee


LEAN = """
namespace Hence.MemoryTests
open World World.Execution IR.Auto
set_option maxRecDepth 32000

def setup (op : UInt8) (stack : List Nat) (gas : Nat) (readOnly : Bool) : Process :=
  let f : Frame := ⟨400,400,100,0,[],gas,readOnly⟩
  let j : State := {ledger := {state := {}, code := fun _ => [op]}}
  {start j f with cpu := ⟨0,stack,(List.range 32).map Nat.toUInt8⟩}

def failure (p : Process) : Bool :=
  (FrameAbort.demand p).fails p.env.gas &&
    match step p with
    | .halt .exception 0 => true
    | _ => false

def checkCopy (row : Nat × Nat × Nat × Nat × List Nat) : Bool :=
  let (dst,src,size,fee,words) := row
  let output := words.flatMap (EVM.write 32)
  [true,false].all fun ro =>
    let before := setup 0x5e [dst,src,size,15] fee ro
    failure {before with env := {before.env with gas := fee-1}} &&
      FrameAbort.demand before == .gas fee &&
      match step before with
      | .next q =>
        q.env.gas == 0 && q.cpu.pc == 1 && q.cpu.stack == [15] &&
          32 * EVM.words q.cpu.memory.length == output.length &&
          EVM.slice q.cpu.memory 0 output.length == output
      | _ => false

-- The two other copies use different source bounds even when size is zero.
example : (match step (setup 0x37 [0,2^256-1,1] 6 true) with
           | .next q => q.env.gas == 0 && q.cpu.memory.length == 32
           | _ => false) && failure (setup 0x3e [0,1,0] 3 true) := by native_decide

def matchesToken (code : Bytes) (tx : Bytes × Bytes × Nat) : Bool :=
  let j : State := {ledger := {state := {}, code := fun _ => code}}
  let f : Frame := ⟨400,400,100,0,tx.1,1000000,true⟩
  match run j f with
  | some a => a.exit == .returned tx.2.1 && a.gasLeft == f.gas-tx.2.2 && a.observed.isEmpty
  | none => false
"""


def program(stack, *, result=True):
    data = b"\x7f" + MEMORY + b"\x5f\x52"  # MSTORE at offset zero
    data += b"".join(b"\x7f" + n.to_bytes(32, "big") for n in reversed(stack))
    return "0x" + (data + b"\x5e" + (b"\x59\x5f\xf3" if result else b"\0")).hex()


def trace(rpc, tx):
    return rpc.call("debug_traceCall", tx, "latest", {"disableStorage": True})


def anvil():
    sys.path.insert(0, str(lake_build.ROOT / "bench"))
    from run import toolchain, chain, word

    toolchain.activate()
    tokens = {}
    with chain.anvil() as rpc:
        tx = {"from": rpc.call("eth_accounts")[0], "to": "0x" + "55"*20, "gas": hex(1000000)}
        for row in COPIES:
            memory, fee = expected(*row)
            rpc.call("anvil_setCode", tx["to"], program(row))
            result = trace(rpc, tx)
            steps = result["structLogs"]
            i = next(i for i, op in enumerate(steps) if op["op"] == "MCOPY")
            assert not result["failed"] and result["returnValue"] == "0x" + memory.hex(), row
            assert steps[i]["gas"] - steps[i+1]["gas"] == fee, row
            # Terminate immediately after MCOPY. STOP costs zero.
            rpc.call("anvil_setCode", tx["to"], program(row, result=False))
            exact = 21000 + steps[0]["gas"] - steps[i]["gas"] + fee
            assert not trace(rpc, dict(tx, gas=hex(exact)))["failed"], row
            assert trace(rpc, dict(tx, gas=hex(exact-1)))["failed"], row
        for row in FAULTS:
            rpc.call("anvil_setCode", tx["to"], program(row))
            assert trace(rpc, tx)["failed"], row

        for name, (init, code, abi) in toolchain.builds("FixedToken"):
            if name not in {"solc/viaIR/200", "solc/legacy/200"}:
                continue
            receipt = rpc.send({"from": tx["from"], "data": "0x"+init, "gas": hex(10000000)})
            assert receipt["status"] == "0x1", name
            tx["to"] = receipt["contractAddress"]
            assert rpc.call("eth_getCode", tx["to"], "latest") == "0x"+code
            calls = []
            for entry in ["name()", "symbol()", "decimals()", "totalSupply()", "balanceOf(address)"]:
                data = abi[entry] + (word(200).hex() if "address" in entry else "")
                query = dict(tx, data="0x"+data)
                result = trace(rpc, query)
                steps = result["structLogs"]
                assert not result["failed"] and rpc.query(query) == (True, result["returnValue"])
                assert any(s["op"] == "MCOPY" for s in steps) == (entry in {"name()", "symbol()"})
                gas = steps[0]["gas"] - steps[-1]["gas"] + steps[-1]["gasCost"]
                calls.append((list(bytes.fromhex(data)), list(bytes.fromhex(result["returnValue"][2:])), gas))
            tokens[name] = (bytes.fromhex(code), calls)
            if len(tokens) == 2:
                break
    assert len(tokens) == 2
    return tokens


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--anvil", action="store_true", help="also run the pinned bench toolchain")
    args = parser.parse_args()
    if args.anvil and not __debug__:
        parser.error("--anvil requires Python assertions")
    tokens = anvil() if args.anvil else {}
    lake_build.build(*MODULES)
    src = ["import Lean.Elab.BuiltinNotation", *(f"import {m}" for m in MODULES), LEAN]
    rows = []
    for row in COPIES:
        memory, fee = expected(*row)
        # Represent the expected memory by full words to keep elaboration small.
        words = [int.from_bytes(memory[i:i+32], "big") for i in range(0, len(memory), 32)]
        rows.append((*row, fee, words))
    src.append(f"example : {rows}.all checkCopy = true := by native_decide")
    src.append(f"example : {FAULTS}.all (fun xs => failure (setup 0x5e xs 1000000 false)) = true := by native_decide")
    for i, (code, calls) in enumerate(tokens.values()):
        src.append(literal(f"token{i}", "Bytes", code))
        src.append(f"""example (j : State) (f : Frame) (installed : j.ledger.code f.codeAt = token{i})
    (ordinary : Calls.precompile f.codeAt = false) : ∃ a, run j f = some a :=
  FrameSupport.leaf (code:=token{i}) (by native_decide) installed ordinary""")
        src.append(f"example : {calls}.all (matchesToken token{i}) = true := by native_decide")
    src.append("end Hence.MemoryTests")
    lake_build.run(lake_build.ROOT, "env", "lean", "--trust=0", "--stdin",
                   input="\n".join(src), text=True, check=True)
    print(f"MCOPY checked {len(COPIES)} cases and {len(FAULTS)} faults" +
          (", Anvil and 10 calls to deployed solc tokens" if tokens else ""))


if __name__ == "__main__":
    main()

"""Check helper inference for variable layouts, argument positions and return policies."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from backend import checked, fixed, fixed_calls, generate, lift, lift_remote, three_pool

# A different asset book: two coins, issuer at slot 2, amount first on
# mint/burn, in the middle on debit, and only coin 0 measured.
SAMPLE = """
import FormalEVM.ThreePool.Storage
open FormalEVM DSL.Fixed DSL.ThreePool
structure Book where
  left : Nat
  right : Nat
  shares : Nat
def storage (s : Book) := [s.left,s.right,s.shares]
def coin (s : Book) (i : Nat) := if i = 0 then s.left else s.right
def balance (s : Book) (c : Context) (i : Nat) :=
  readWord (coin s i) "credits" [c.sender]
def grant (method : String) (s : Book) (c : Context) (n : Nat) :=
  Assets.move ⟨s.shares,⟨method,[.scalar .uint,.scalar .address],[.scalar .bool],false⟩,
    [n,c.self]⟩ false
def pay (s : Book) (c : Context) (i n : Nat) :=
  Assets.move ⟨coin s i,Assets.transfer,[c.sender,n]⟩ true
def collect (s : Book) (c : Context) (i n : Nat) : Flow Nat := do
  let debit := Assets.move ⟨coin s i,
    ⟨"reserve",[.scalar .address,.scalar .uint,.scalar .address],[.scalar .bool],false⟩,
    [c.self,n,c.sender]⟩ true
  if i = 0 then
    let start ← balance s c i
    debit
    return ← DSL.Checked.sub (← balance s c i) start
  debit
  return n
def plans := [
  infer_call (fun s _ _ => readWord s.shares "issued" []) using storage,
  infer_call (grant "expand") using storage,
  infer_call (grant "reduce") using storage,
  infer_call (fun s c i _ => balance s c i) using storage for_indices 2,
  infer_call pay using storage for_indices 2,
  infer_call collect using storage for_indices 2]
"""


def parse(rows):
    return fixed_calls.Group.parse(rows, reader="issued", writes=("expand", "reduce"))


def rejected(action):
    try:
        action()
    except ValueError:
        return
    raise AssertionError("accepted incompatible call plans")


def synthetic(linked):
    raw = fixed._lake("env", "lean", "--stdin", source=SAMPLE + """
#eval IO.println (Lean.toJson (plans, ["issued()", "expand(uint256,address)",
  "reduce(uint256,address)", "credits(address)", "reserve(address,uint256,address)"].map EVM.methodID)).compress
""")
    rows, (issued, expand, reduce, credits, reserve) = json.loads(raw)
    group = parse(rows)
    assert group.lookup(2, issued) == "issued"
    rejected(lambda: group.lookup(1, issued))
    rejected(lambda: group.lookup(2, credits))
    assert group.measured == (0,)
    img = generate.Image()
    # A one-byte rejection PC and two-byte return labels, as in the host.
    img.emit("STOP reject: DEST 0 0 REVERT " + "STOP " * 256)
    group.emit(lambda text: img.emit(checked.checked(text, "reject")),
               reject="@reject JUMPI", call=three_pool.call, query="balance", pay="pay",
               pull="reserve", collect="credit", shared="grant")
    ops = [("issued", (), "POP"), ("expand", ("7",), ""), ("reduce", ("9",), ""),
           ("pay", ("1", "12"), ""), ("credit", ("0", "6"), "POP")]
    for name, args, pop in ops:
        call = three_pool.call(name, name + ".return", *args)
        img.emit(f"{name}.body: 1 0 TSTORE {call} {pop} 0 0 TSTORE STOP")
    code = img.link()
    # Check the actual byte windows, not just the metadata returned from Lean.
    for name, asm in [
        ("issued", f"{issued} 0 STORE 32 0 4 28 2 SLOAD"),
        ("expand", str(expand)), ("reduce", str(reduce)),
        ("grant", "0 STORE 32 STORE ADDRESS 64 STORE 32 0 68 28 0 2 SLOAD GAS CALL"),
        ("balance", f"{credits} 0 STORE CALLER 32 STORE SLOAD"),
        ("reserve", f"SLOAD SWAP1 64 STORE {reserve} 0 STORE ADDRESS 32 STORE CALLER 96 STORE "
                    "32 0 100 28 0 DUP6 GAS CALL"),
        ("credit", "DUP1 0 EQ")]:
        expected = generate.Image()
        expected.emit("DEST " + asm)
        assert code.startswith(expected.link(), img.labels[name]), name
    checks = ["import FormalEVM.IR.Auto.Remote.Sequence.Trace",
              "open FormalEVM EVM IR.Auto.FrameProof.Remote.Sequence",
              "set_option maxRecDepth 32000", f"def rt : Bytes := {list(code)}"]
    for name, _, _ in ops:
        start = img.labels[name + ".body"]
        tr = lift_remote.trace(code, start, effects=True, mixed=True, arithmetic=True)
        if name == "credit":
            assert tr.count(".invoke") == 2 and tr.count(".move (.optional") == 2
        checks.append(f"#guard Trace.check rt (jumpdests rt) {tr} {start + len(lift.ACQUIRE)}")
    if linked:
        fixed._lake("build", "FormalEVM.IR.Auto.Remote.Sequence.Trace")
        fixed._lake("env", "lean", "--trust=0", "--stdin", source="\n".join(checks))

    for index, key, value in [(2, "slot", 1), (2, "policy", "optional"), (3, "slot", 2),
                              (4, "policy", "true"), (5, "tag", 42)]:
        bad = deepcopy(rows)
        bad[index][0]["call"][key] = value
        rejected(lambda: parse(bad))
    bad = deepcopy(rows)
    bad[5][0]["meter"]["args"] = ["self"]
    rejected(lambda: parse(bad))


def invalid_sources():
    variants = [
        ("[n,c.self]", "[c.self,n]", "incompatible external interface"),
        ("[n,c.self]", "[n+1,c.self]", "unsupported external argument"),
        ("DSL.Checked.sub", "DSL.Checked.add", "unsupported external call continuation"),
        ("return n", "return 0", "expected an external request"),
    ]
    for old, new, reason in variants:
        assert SAMPLE.count(old) == 1
        try:
            fixed._lake("env", "lean", "--stdin", source=SAMPLE.replace(old, new))
        except RuntimeError as err:
            assert reason in str(err), str(err)
        else:
            raise AssertionError(f"accepted invalid source edit: {old} -> {new}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true", help="also replay all synthetic byte traces")
    args = parser.parse_args()
    pool = three_pool.external()
    assert pool.lookup(9, 0x18160DDD) == "supply" and pool.measured == (2,)
    synthetic(args.linked)
    invalid_sources()
    print("Fixed calls: inferred six helpers, relocated slots, reordered ABI and measured credit, "
          "rejected invalid source edits and plans")

"""Infer shared external word reads and check linked bytes without editing the image generator."""
import argparse
import json
from pathlib import Path
import sys
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from backend import fixed, fixed_remote, fixed_series, generate, lift, lift_remote, three_math, three_pool

SAMPLE = """
import FormalEVM.IR.Auto.InferSeries
open FormalEVM DSL.Fixed IR.Auto
open scoped DSL.Fixed
structure Book where
  operator : Nat
  east : Nat
  west : Nat
  a : Nat
  b : Nat

def layout (s : Book) := [s.operator,s.east,s.west,s.a,s.b]
def moved (s : Book) := [s.a,s.b,s.east,s.west,s.operator]
def entries : List (Endpoint Book) := api (s, msg) {
  external snapshot() => do
    require (msg.sender = s.operator)
    let y ← readWord s.west "weight" [msg.sender]
    let x ← readWord s.east "weight" [msg.sender]
    pure { state := { s with a := x, b := y } }
  view gap(k : uint256) : uint256 => do
    require (k < 2)
    let who := if k == 0 then s.east else s.west
    let old := if k == 0 then s.a else s.b
    let x ← readWord who "weight" [msg.sender]
    return ← DSL.Checked.sub x old
}
"""


def reject(data):
    try:
        fixed_series.Series.parse(data)
    except ValueError:
        return
    raise AssertionError(f"accepted invalid series {data}")


def synthetic(linked):
    source = SAMPLE + """
def first := infer_series entries selecting [0,1] using layout
def second := infer_series entries selecting [1,0] using moved
#eval IO.println (Lean.toJson [first,second]).compress
"""
    rows, moved = json.loads(fixed._lake("env", "lean", "--stdin", source=source))
    normal = fixed_series.Series.parse(rows)
    other = fixed_series.Series.parse(moved)
    assert normal.arg == other.arg == "sender"
    assert [r.name for r in normal.rows] == ["snapshot", "gap"]
    assert normal.rows[0].owner == 0 and normal.rows[0].pairs == ((2, 4), (1, 3))
    assert other.rows[1].owner == 4 and other.rows[1].pairs == ((3, 1), (2, 0))
    assert other.rows[0].pairs == ((2, 0), (3, 1))
    checks = ["import FormalEVM.IR.Auto.Remote.Trace",
              "open FormalEVM EVM IR.Auto.FrameProof.Remote",
              "set_option maxRecDepth 16000"]
    for i, plan in enumerate((normal, other)):
        image = generate.Image()
        image.emit("STOP reject: DEST 0 0 REVERT reply: DEST 0 STORE 32 0 RETURN done: DEST 0 0 TSTORE STOP")
        plan.emit_reader(image.emit, reader="read")
        image.emit(fixed_remote.STRICT_WORD)
        actions = {row.name for row in plan.rows if row.owner is not None}
        plan.emit(lambda name: image.emit(name + (": 1 0 TSTORE" if name in actions else ":")),
                  lambda text: image.emit(three_math.checked(text, "reject")),
                  reader="read", arg="4 LOAD", reject="@reject JUMPI",
                  reply="@reply JUMP", done="@done JUMP")
        code = image.link()
        assert code.count(generate.push(plan.tag)) == 1
        checks.append(f"def rt{i} : Bytes := {list(code)}")
        for row in plan.rows:
            trace = lift_remote.trace(code, image.labels[row.name], effects=row.owner is not None)
            assert trace.count(".invoke") == (len(row.pairs) if row.owner is not None else 1)
            pc = image.labels[row.name] + (len(lift.ACQUIRE) if row.owner is not None else 0)
            checks.append(f"#guard Trace.check rt{i} (jumpdests rt{i}) {trace} {pc}")
    if linked:
        fixed._lake("build", "FormalEVM.IR.Auto.Remote.Trace")
        fixed._lake("env", "lean", "--trust=0", "--stdin", source="\n".join(checks))
    # An indexed projection has no scatter step. A snapshot may scatter, but
    # cannot write through an address that a subsequent call will still use.
    reject([dict(rows[1], pairs=[[1, 3], [3, 4]])])
    reject([dict(rows[0], pairs=[[1, 2], [2, 3]])])
    reject([dict(rows[0], pairs=[[1, 3], [2, 3]])])
    reject([rows[0], dict(rows[1], arg="self")])
    invalid = SAMPLE + """
def loose (target : Nat) (name : String) (args : List Nat) : Flow Nat :=
  .call ⟨target,⟨name,[.scalar .address],[.scalar .uint],true⟩,args⟩ fun
    | .returned [x] => .done x
    | _ => .fail
def ignored := infer_series discard selecting [0] using layout
def incompatible := infer_series mixed selecting [0] using layout
def notGuarded := infer_series unbounded selecting [1] using layout
def notStrict := infer_series unchecked selecting [0] using layout
def wrongOperation := infer_series addition selecting [1] using layout
"""
    variants = [
        ("discard", "b := y", "b := s.b"),
        ("mixed", 's.west "weight"', 's.west "other"'),
        ("unbounded", "k < 2", "k ≤ 2"),
        ("unchecked", "readWord s.west", "loose s.west"),
        ("addition", "DSL.Checked.sub", "DSL.Checked.add"),
    ]
    more = "".join(("def " + name + SAMPLE.split("def entries")[1]).replace(old, new)
                   for name, old, new in variants)
    invalid = invalid.replace("def ignored", more + "def ignored")
    try:
        fixed._lake("env", "lean", "--stdin", source=invalid)
    except RuntimeError as err:
        assert str(err).count("error:") == len(variants), str(err)
        assert str(err).count("expected a series slot for") == 2, str(err)
        assert all(text in str(err) for text in (
            "expected a common peer interface", "expected a bounded series index",
            "expected a strict one-word view call")), str(err)
    else:
        raise AssertionError("unsupported DSL changes accepted")


def integrated():
    plans = fixed_series.load("FormalEVM.ThreePool.Storage", "FormalEVM.DSL.ThreePool.methods",
                              [19, 21], "FormalEVM.ThreePool.storage")
    generate_body = three_pool.generate_body

    def inferred(image, methods, events):
        # Preserve every unrelated instruction and the host's ABI and lock
        # prefixes. Reassemble the complete image after replacing the bodies.
        generate_body(image, methods, events)
        src = image.source
        reader = generate.Image()
        plans.emit_reader(reader.emit, reader="funds")
        src[src.index("funds:"):src.index("read:")] = reader.source
        fragment = generate.Image()

        def arm(name):
            end = src.index(name + ".body:") + 1
            if not methods[name][2]:
                assert src[end:end+3] == ["1", "0", "TSTORE"]
                end += 3
            fragment.source.extend(src[src.index(name + ":"):end])

        plans.emit(arm, lambda text: fragment.emit(three_math.checked(text, "reject")),
                   reader="funds", sites=("surplus", "donation"), arg=three_pool.I,
                   reject=three_pool.BAD, reply=three_pool.EXIT, done=three_pool.END)
        src[src.index("admin_balances:"):src.index("withdraw_admin_fees:")] = fragment.source

    baseline = three_pool.runtime()
    with patch.object(three_pool, "generate_body", inferred):
        candidate = three_pool.runtime()
    assert candidate == baseline, "different linked bytes, labels or dispatch mode"
    code, labels, _ = candidate
    anchor = min(labels[k] for k in ("getD", "solveY", "ramp"))
    assert three_pool.regions.image(code, anchor) in (ROOT / "FormalEVM/ThreePool/Code.lean").read_text()
    lifted = lift_remote.module("FormalEVM.ThreePool", code, {
        "surplusBody": (labels["admin_balances.body"], False),
        "donationBody": (labels["donate_admin_fees.body"], True)})
    assert lifted == (ROOT / "FormalEVM/ThreePool/RemoteHints.lean").read_text()
    print(f"Matched {len(code)} linked bytes, all labels, dispatch mode and both remote traces")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true", help="also run Trace.check on the new layouts")
    args = parser.parse_args()
    integrated()
    synthetic(args.linked)
    print("Checked relocated slots, reversed read order, caller argument and invalid DSL changes")

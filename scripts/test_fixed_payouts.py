"""Exercise inference of conditional checked payments and compare the complete linked image."""
import argparse
import json
from pathlib import Path
import sys
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from backend import checked, fixed, fixed_remote, fixed_series, generate, lift, lift_remote, three_pool


def integrated():
    rows = fixed_series.load("FormalEVM.ThreePool.Storage", "FormalEVM.DSL.ThreePool.methods",
                             [19, 21, 20], "FormalEVM.ThreePool.storage")
    generate_body = three_pool.generate_body

    def inferred(image, methods, events):
        generate_body(image, methods, events)
        src = image.source

        def replace(start, stop, build):
            part = generate.Image()
            build(part.emit)
            src[src.index(start + ":"):src.index(stop + ":")] = part.source

        replace("funds", "read", lambda emit: rows.emit_reader(emit, reader="funds"))
        replace("pay", "pull", lambda emit: rows.emit_payer(emit, payer="pay", ack="coinReply"))

        def methods_from_dsl(emit):
            def arm(name):
                end = src.index(name + ".body:") + 1
                if not methods[name][2]:
                    assert src[end:end+3] == ["1", "0", "TSTORE"]
                    end += 3
                emit(" ".join(src[src.index(name + ":"):end]))

            rows.emit(arm, lambda text: emit(checked.checked(text, "reject")),
                      reader="funds", payer="pay", sites=("surplus", "donation", "admin"),
                      skip="skip", sent="sent", arg=three_pool.I, reject=three_pool.BAD,
                      reply=three_pool.EXIT, done=three_pool.END)

        replace("admin_balances", "get_virtual_price", methods_from_dsl)

    baseline = three_pool.runtime()
    with patch.object(three_pool, "generate_body", inferred):
        candidate = three_pool.runtime()
    assert candidate == baseline, "different linked bytes, labels or dispatch mode"
    code, labels, _ = candidate
    anchor = min(labels[k] for k in ("getD", "solveY", "ramp"))
    assert three_pool.regions.image(code, anchor) in (ROOT / "FormalEVM/ThreePool/Code.lean").read_text()
    lifted = lift_remote.module("FormalEVM.ThreePool", code, {
        "withdrawBody": (labels["withdraw_admin_fees.body"], True)}, mixed=True)
    assert lifted == (ROOT / "FormalEVM/ThreePool/SequenceHints.lean").read_text()
    print(f"Matched {len(code)} linked bytes, all labels, dispatch mode and full payment trace")


PREFIX = """
import FormalEVM.IR.Auto.InferSeries
open FormalEVM DSL.Fixed IR.Auto
open scoped DSL.Fixed
structure Ledger where
  left : Nat
  right : Nat
  a : Nat
  b : Nat
  manager : Nat

def storage (s : Ledger) := [s.a, s.manager, s.b, s.right, s.left]
def grant (target recipient quantity : Nat) (name : String) : Flow Unit :=
  .call ⟨target, ⟨name,[.scalar .address,.scalar .uint],[.scalar .bool],false⟩, [recipient,quantity]⟩ fun
    | .returned [1] => .done ()
    | .returned [] => .done ()
    | _ => .fail
"""
ENTRY = """
def entries : List (Endpoint Ledger) := api (s, msg) {
  external settle() => do
    require (msg.sender = s.manager)
    let r ← readWord s.right "score" [msg.sender]
    let x ← DSL.Checked.sub r s.b
    if x > 0 then grant s.right msg.sender x "bonus"
    let l ← readWord s.left "score" [msg.sender]
    let y ← DSL.Checked.sub l s.a
    if y > 0 then grant s.left msg.sender y "bonus"
    pure { state := s }
}
def plans := infer_series entries selecting [0] using storage
"""


def synthetic(linked):
    raw = fixed._lake("env", "lean", "--stdin", source=PREFIX + ENTRY + """
#eval IO.println (Lean.toJson (plans, EVM.methodID "bonus(address,uint256)")).compress
""")
    rows, method = json.loads(raw)
    plan = fixed_series.Series.parse(rows)
    assert plan.arg == "sender" and plan.payer == method
    row, = plan.rows
    assert row.pays and row.owner == 1 and row.pairs == ((3, 2), (4, 0))
    image = generate.Image()
    # Keep the host's reject PC short and its shared acknowledgment PC wide.
    image.emit("STOP reject: DEST 0 0 REVERT done: DEST 0 0 TSTORE STOP " + "STOP " * 256)
    plan.emit_reader(image.emit, reader="score")
    image.emit(fixed_remote.STRICT_WORD)
    plan.emit_payer(image.emit, payer="bonus", ack="result")
    image.emit("result: DEST ISZERO @reject JUMPI POP RETURNDATASIZE ISZERO @ok JUMPI @truth JUMP "
               "truth: DEST RETURNDATASIZE 32 XOR @reject JUMPI 0 MLOAD 1 XOR @reject JUMPI ok: DEST JUMP")
    plan.emit(lambda name: image.emit(name + ": 1 0 TSTORE"),
              lambda text: image.emit(checked.checked(text, "reject")),
              reader="score", payer="bonus", arg="4 LOAD", reject="@reject JUMPI",
              reply="@reply JUMP", done="@done JUMP")
    code = image.link()
    assert code.count(generate.push(method)) == 1
    start = image.labels[row.name]
    trace = lift_remote.trace(code, start, effects=True, mixed=True)
    assert ".move (.shared" in trace and ".invoke" in trace
    if linked:
        fixed._lake("build", "FormalEVM.IR.Auto.Remote.Sequence.Trace")
        fixed._lake("env", "lean", "--trust=0", "--stdin", source=f"""
import FormalEVM.IR.Auto.Remote.Sequence.Trace
open FormalEVM EVM IR.Auto.FrameProof.Remote.Sequence
set_option maxRecDepth 32000
def rt : Bytes := {list(code)}
#guard Trace.check rt (jumpdests rt) {trace} {start + len(lift.ACQUIRE)}
""")
    invalid = [
        ("x > 0", "x > 1"),
        ("s.right msg.sender", "s.right msg.self"),
        ("s.right msg.sender", "s.left msg.sender"),
        ('x "bonus"', '(x + 1) "bonus"'),
        ('y "bonus"', 'y "award"'),
        ("DSL.Checked.sub r s.b", "DSL.Checked.sub s.b r"),
        ("state := s", "state := {s with a := 0}"),
        ('then grant s.right msg.sender x "bonus"',
         'then do\n      grant s.right msg.sender x "bonus"\n      grant s.right msg.sender x "bonus"'),
        ("| .returned [] => .done ()", "| .returned [] => .fail"),
    ]
    variants = []
    for i, (old, new) in enumerate(invalid):
        assert (PREFIX + ENTRY).count(old) == 1
        body = (PREFIX + ENTRY).replace(old, new).split("open scoped DSL.Fixed")[1]
        variants.append(f"namespace V{i}\n{body}\nend V{i}\n")
    try:
        fixed._lake("env", "lean", "--stdin",
                    source=PREFIX.split("structure Ledger")[0] + "".join(variants))
    except RuntimeError as err:
        msg = str(err)
        assert msg.count("error:") == len(invalid), msg
        assert msg.count("unsupported payment condition, arguments or response") == 5, msg
        for reason in ("expected a common payment interface", "expected a series slot for",
                       "unrelated storage change", "different payment continuations"):
            assert reason in msg, msg
    else:
        raise AssertionError("invalid payment flow accepted")
    print("Checked a two-peer action, custom selectors, reordered slots and nine invalid source edits")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true", help="run Trace.check for the two-peer action")
    args = parser.parse_args()
    integrated()
    synthetic(args.linked)

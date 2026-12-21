"""Check full delegated updates and the exact ABI bytes of each typed denial."""
import fixed_views as v
from backend import generate, lift_remote
from test_pair_replay import MODULE, SMALL, TACTIC

PROOF = """
import Hence.IR.Auto.Remote.Sequence.PairGuard
import Hence.IR.Auto.Remote.Sequence.LocalBound
namespace Hence.IR.Auto.FrameProof.Remote.Sequence
open EVM DSL.Fixed
set_option maxRecDepth 20000
set_option maxHeartbeats 200000
def declared : ErrorDecl := ⟨"Denied",[.scalar .address,.scalar .uint,.scalar .uint]⟩
def obligation (tr : Trace) : Prop :=
  ∀ (σ : Type) (data : Nat → Nat) (i : Input) (e : Storage.Env)
    (clock : Nat) (logs : List Storage.Log) (Q : Postcondition σ)
    (s : Storage.State) (k : Unit → DSL.Fixed.Flow (Result σ)) (available : Nat),
    s.current (LP.limit (data 4) e.caller) = available →
    (¬ data 68 ≤ available → declared.accepts [e.caller, available, data 68] = true) →
    (data 68 ≤ available → Trace.eval data i e clock logs Q .done [available]
      (s.touch (LP.limit (data 4) e.caller)) [data 4,e.caller] (k ())) →
    Trace.eval data i e clock logs Q tr [] s []
      ((requireOr (data 68 ≤ available) declared [e.caller,available,data 68]).bind k)

theorem tag : declared.selector = 701824544 := by native_decide
macro "check_guard" : tactic => `(tactic|
  (unfold obligation
   intros
   with_reducible apply pairGuard
   · with_reducible assumption
   · decide +kernel
   · decide +kernel
   · with_reducible exact tag.symm
   · with_reducible assumption
   · with_reducible assumption))
"""


def guarded_source(source, book, pairs, first_write):
    return source.replace("  constructor", """  error Denied(address, uint256, uint256)
  error Insufficient(address, uint256, uint256)
  constructor""").replace("=>\n    update s { " + first_write, f"""=> do
    require (n ≤ s.{pairs} owner msg.sender) else Denied(msg.sender, s.{pairs} owner msg.sender, n)
    require (n ≤ s.{book} owner) else Insufficient(owner, s.{book} owner, n)
    update s {{ """ + first_write)


def compile_guard(ns, source, book, pairs, first_write, debit):
    source = guarded_source(source, book, pairs, first_write)
    pre = v._prelude(ns, source)
    plan, getters, updates, methods, _, remotes, sends, _ = v.propose(pre, ns)
    (name, row), = [(n, r) for n, r in updates.rows.items() if r.get("errors")]
    assert row["tests"] == [["le", ["arg", 2], ["slot", 2]], ["le", ["arg", 2], ["slot", 0]],
                            [debit, ["slot", 2], ["arg", 2]]]
    assert row["writes"] == [[2, ["temp", 0]]]
    assert row["errors"]["1"]["args"] == [["arg", 0], ["slot", 0], ["arg", 2]]
    # A compiler proposal may reorder complete guards, never just the
    # comparisons or their failure operands. Do not accept the same cell twice.
    table = row["errors"]
    tests = row["tests"]
    rev = [tests[1], tests[0], tests[2]]
    swapped = {"0": table["1"], "1": table["0"]}
    v.fixed_updates._indexed_row(dict(row, tests=rev, errors=swapped))
    v.fixed_updates._indexed_row(dict(row, tests=tests[1:], errors={"0": table["1"]}))
    for bad in (dict(row, tests=rev), dict(row, errors=swapped),
                dict(row, tests=[tests[0], tests[0], tests[2]], errors={"0": table["0"], "1": table["0"]})):
        try:
            v.fixed_updates._indexed_row(bad)
        except ValueError as exc:
            assert "unsupported typed delegated guards" in str(exc), exc
        else:
            raise AssertionError("accepted a mismatched guard")
    runtime = v.fixed_update_image.compile_runtime(
        updates, getters=getters, methods=methods, order=list(methods),
        remotes=list(v.fixed_remote.plans(remotes)), sends=sends,
        expected_calls=100, creation_plan=plan)
    idx = list(methods).index(name)
    assert idx in runtime.action_indices
    pc = runtime.body_pc[idx]
    path = v.lift.guarded_reason(runtime.code, pc)
    # Re-lift the modified bytes. They still form valid traces, but no longer
    # implement the ABI selector or requested amount from the DSL.
    old, new = (("6329d4fe20", "6329d4fe21") if debit == "subFinite"
                else ("60443560a052", "60243560a052"))
    bad = runtime.code.replace(bytes.fromhex(old), bytes.fromhex(new), 1)
    changed = v.lift.guarded_reason(bad, pc)
    assert changed != path
    hashes = " nativeHashes" if debit == "subFinite" else ""
    replay = f"{TACTIC} errors pairErrors{hashes}"
    prop = f"obligations (PairWrites.ImplementsTrace events slots pairBase) (pick _root_.{ns}.methods [{idx}])"
    request = f"""import Hence.{MODULE}
{pre}
namespace Hence.FixedRequest
open EVM IR DSL.Fixed IR.Auto IR.Auto.Batch IR.Auto.FrameProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 64000
def pairErrors : List ErrorDecl := declared_errors {ns}
def changes : List PairWrites.Trace := [.inr {path}]
theorem accepted : {prop} changes := by
  {replay}
#print axioms accepted
def altered : List PairWrites.Trace := [.inr {changed}]
example : {prop} altered ∨ True := by
  fail_if_success (left; {replay}; done)
  exact Or.inr True.intro
"""
    out = v.fixed._lake("env", "lean", "--trust=0", "--stdin", source=request)
    assert "sorryAx" not in out and "accepted" in out, out
    prefix, failure = v.fixed_updates.pair_guard(row, "denied")
    image = generate.Image()
    image.emit(f"1 0 TSTORE {prefix} 0 0 TSTORE STOP {failure}")
    return image.link()


def trace(n, code, *, valid=False):
    hint = lift_remote.trace(code, 0, effects=True, mixed=True)
    src = f"""
def bytes{n} : Bytes := {list(code)}
abbrev tr{n} : Trace := {hint}
#guard tr{n}.check bytes{n} (jumpdests bytes{n}) 4
#guard tr{n}.localLimit.isSome
"""
    if valid:
        return src + f"""
theorem accepted{n} : obligation tr{n} := by check_guard
#print axioms accepted{n}
"""
    return src + f"""
#guard !(tr0.check bytes{n} (jumpdests bytes{n}) 4)
example : obligation tr{n} ∨ True := by
  fail_if_success (left; check_guard; done)
  exact Or.inr True.intro
"""


def main():
    source = (v.fixed.ROOT / "examples/fixed/Token.lean").read_text()
    v.build_modules(MODULE, *v.MIXED, *v.address_modules(source), "IR.Auto.Remote.Sequence.PairGuard",
                    "IR.Auto.Remote.Sequence.LocalBound")
    code = compile_guard("Token", source, "balances", "limits", "balances[owner]", "subFinite")
    assert code == compile_guard("Tickets", SMALL, "tickets", "permits", "permits[owner, msg.sender]", "sub")
    program = PROOF + trace(0, code, valid=True)
    # PUSH2 destinations in larger images. The gap follows an unconditional STOP.
    pc = code.index(bytes.fromhex("6024575f5f5d00"))
    failure = pc + 7
    wide = code[:pc] + bytes.fromhex("610100575f5f5d00") + bytes(255 - failure) + code[failure:]
    program += trace(5, wide, valid=True)
    for n, (old, new) in enumerate((("600435", "602435"), ("604435606052", "602435606052"),
                                    ("6329d4fe20", "6329d4fe21")), 1):
        changed = code.replace(bytes.fromhex(old), bytes.fromhex(new), 1)
        assert changed != code
        program += trace(n, changed)
    try:
        trace(4, code.replace(bytes.fromhex("60405f20"), bytes.fromhex("60205f20")))
    except ValueError as exc:
        assert "expected KECCAK over two words" in str(exc)
    else:
        raise AssertionError("accepted a non-pair hash")
    out = v.fixed._lake("env", "lean", "--trust=0", "--stdin", source=program)
    assert "sorryAx" not in out and "accepted" in out, out
    print("Verified delegated updates and typed denials. Rejected owner, amount, selector and hash mutations.")


if __name__ == "__main__":
    main()

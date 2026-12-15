"""Exercise parallel slot captures, checked arithmetic and generated histories."""
import argparse
from dataclasses import replace
from pathlib import Path
from tempfile import TemporaryDirectory

from test_fixed_updates import ROOT, SAMPLE, compile_runtime, compile_sample, fixed, reject, replay

# Interleave opposite permutations, a chained calculation and a guarded
# transfer with the original setters, event, swap and time-dependent update.
MORE = """
  external rotateLeft() => do
    require (msg.sender = s.manager)
    pure {state := {s with left := s.right, right := s.deadline, deadline := s.left},
          logs := [⟨changed,[msg.sender,s.left]⟩]}
  external bounded(x : uint256, cap : uint256) => do
    let n ← DSL.Checked.add s.left x
    require (0 < n ∧ n ≤ cap)
    let m ← DSL.Checked.sub n s.right
    pure {state := {s with left := m, right := n}, logs := [⟨changed,[msg.sender,n]⟩]}
  external rotateRight() => do
    pure {state := {s with left := s.deadline, right := s.left, deadline := s.right}}
  external distribute(x : uint256) => do
    let n ← DSL.Checked.sub s.left x
    let m ← DSL.Checked.add s.right x
    pure {state := {s with left := n, right := m}, logs := [⟨changed,[msg.sender,m]⟩]}
"""
SOURCE = SAMPLE.replace("  external adjust", MORE + "  external adjust")


def local():
    fixed._lake("build", "FormalEVM.IR.Auto.UpdateReplay", "FormalEVM.IR.Auto.InferUpdates",
                "FormalEVM.DSL.Fixed.Syntax", "FormalEVM.IR.Auto.NamedStorage")
    actions = compile_sample(SOURCE)
    runtime = compile_runtime(actions)
    assert runtime.bounded and len(runtime.arms) == 8
    for name, slots in (("rotateLeft", [2, 3, 1]), ("rotateRight", [3, 1, 2])):
        assert actions.rows[name]["writes"] == [
            [i, ["slot", slot]] for i, slot in enumerate(slots, 1)]
    cert = replay(SOURCE, runtime)
    assert cert.count(".calc .add") == cert.count(".calc .sub") == 2
    fixed._lake("env", "lean", "--trust=0", "--stdin", source=cert)
    print(f"Replayed {len(runtime.arms)} actions in {len(runtime.code)} bytes", flush=True)

    # Re-lift valid bytecode with a wrong slot in a three-cycle. Header,
    # labels and widths still match, but the state transition must fail.
    code = bytearray(runtime.code)
    start, end = runtime.body_pc[1:3]
    i = code.index(bytes.fromhex("600354"), start, end)
    code[i + 1] = 2
    reject(replay(SOURCE, replace(runtime, code=bytes(code))), "error:", "obligations")
    # Original runtime and ABI, different checked producer. A bound on n
    # cannot replace the need to prove which value actually flows to it.
    reject(replay(SOURCE.replace("Checked.add s.left x", "Checked.sub s.left x"), runtime),
           "error:", "obligations")
    print("Rejected a stale cyclic read and a substituted producer", flush=True)


def linked():
    import fixed_views

    path = ROOT / "examples/fixed/Buckets.lean"
    with TemporaryDirectory() as directory:
        out = Path(directory)
        fixed_views.run("build", path, out)
        proof = (out / "Certificate.lean").read_text()
        assert ".calc .add" in proof and ".calc .sub" in proof
        assert "verify_state_invariant" in proof and "Timed.Total" in proof
        fixed_views.run("verify", path, out)
        # A plausible replacement invariant holds at initialization but
        # excludes a legal rotation. Keep the same ABI and bytecode.
        expected = (out / "Expected.lean").read_text()
        stale = expected.replace("s.left + s.right + s.reserve =", "s.left =")
        assert stale != expected
        reject(stale + "\n" + proof.removeprefix("import Expected\n"), "omega could not prove")
        print("Rejected a non-inductive replacement invariant", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true", help="include creation and arbitrary histories")
    args = parser.parse_args()
    local()
    if args.linked:
        linked()

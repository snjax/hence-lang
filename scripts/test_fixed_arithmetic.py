"""Exercise parallel slot captures, checked arithmetic and generated histories."""
import argparse
from dataclasses import replace
from pathlib import Path
from tempfile import TemporaryDirectory

from test_fixed_updates import ROOT, SAMPLE, compile_runtime, compile_sample, fixed, reject, replay
from backend import fixed_arithmetic, fixed_updates, lift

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
    update s { left -= x, right += x } emit changed(msg.sender, x)
"""
SOURCE = SAMPLE.replace("  external adjust", MORE + "  external adjust")


def computed_views():
    """Exercise the arithmetic wrapper in the ordinary router without invoking Lean."""
    methods = {f"add{i}": (0x11223340 + i, 1, True) for i in range(3)}
    calculations = tuple(fixed_arithmetic.Calculation.plan({
        "name": name, "inputs": ["uint256"], "result": 0,
        "steps": [{"calc": ["add", ["slot", i], ["arg", 0]]}],
    }, methods) for i, name in enumerate(methods))
    updates = fixed_updates.Updates(())
    # Three returns stay inline. A fourth, even an indexed read, makes sharing cheaper.
    for fields, exits in (([], 3), ([["stored", 3, "uint256", 256]], 1)):
        catalogue = methods | ({"stored": (0x55667788, 1, True)} if fields else {})
        group = fixed_arithmetic.Views(fixed.Getters.parse(fields), calculations)
        for guarded in (True, False):
            options = dict(getters=group, methods=catalogue, guarded=guarded)
            image = compile_runtime(updates, **options, stack_windows=not guarded)
            assert len(image.arms) == len(catalogue)
            assert image.code.count(lift.SIZED_RETURN) == exits
            if fields and not guarded:
                assert bytes.fromhex("6004358060081c") in image.code  # keep index for SLOAD
            assert compile_runtime(updates, **options, match_code=image.code).code == image.code


def local():
    fixed._lake("build", "FormalEVM.IR.Auto.UpdateReplay", "FormalEVM.IR.Auto.InferUpdates",
                "FormalEVM.DSL.Fixed.Syntax", "FormalEVM.IR.Auto.NamedStorage")
    actions = compile_sample(SOURCE)
    runtime = compile_runtime(actions)
    assert runtime.bounded and len(runtime.arms) == 8
    for name, slots in (("rotateLeft", [2, 3, 1]), ("rotateRight", [3, 1, 2])):
        assert actions.rows[name]["writes"] == [
            [i, ["slot", slot]] for i, slot in enumerate(slots, 1)]
    # All uses of Changed have the same log signature and ABI layout.
    # The shared tail must still be checked on each independent path.
    signature = int(actions.rows["rotateLeft"]["logs"][0]["tag"]).to_bytes(32, "big")
    assert runtime.code.count(signature) == 1
    changed = bytearray(runtime.code)
    changed[changed.index(signature) + 31] ^= 1
    reject(replay(SOURCE, replace(runtime, code=bytes(changed))), "error:", "obligations")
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
    computed_views()
    local()
    if args.linked:
        linked()

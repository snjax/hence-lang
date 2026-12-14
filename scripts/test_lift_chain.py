"""Exercise pure-chain discovery. --replay checks quote counterexamples on their actual bytes."""
import argparse
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from backend import checked, generate, lift, lift_chain, lift_kernel, three_math, three_pool


def refuses(code, pc, arity, reject=0, kernels=None, **options):
    try:
        lift_chain.lift(code, pc, arity, reject, kernels or {}, **options)
    except ValueError:
        return
    raise AssertionError(f"unexpected chain at {pc} with arity {arity}")


def synthetic():
    # Divide twice using the same routine, first on input words, then on
    # the previous result and a constant. The exterior return PC is unknown.
    image = generate.Image()
    image.emit(checked.checked("""
        reject: DEST 0 0 REVERT
        start: DEST @first SWAP2 SWAP1 @divide JUMP
        first: DEST @second 2 SWAP1 SWAP2 @divide JUMP
        second: DEST 1 ADD! SWAP1 JUMP
        divide: DEST DIV! SWAP1 JUMP
    """, "reject"))
    code = image.link()
    addr = image.labels
    start, first, second, div = (addr[k] for k in ("start", "first", "second", "divide"))
    chain = lift_chain.lift(code, start, 2, 0, {})
    assert [s.pc for s in chain.steps] == [start, div, first, div, second]
    assert [s.width for s in chain.steps] == [2, 3, 1, 3, 1]
    assert chain.steps[1].ops == (".bin .div", ".swap 1")
    assert chain.steps[-1].ops == (".literal 1 1", ".bin .add")
    assert chain.peak == 4
    compact = lift_chain.lift(code, start, 2, 0, {div: ("M.divide", 2)})
    assert [s.dest for s in compact.steps] == [div, first, div, second, None]
    assert compact.lean().count("(.call M.divide ") == 2
    assert compact.lean().endswith("(.exit 1 [.literal 1 1,.bin .add])))))")
    refuses(code, start, 2, reject=second)
    refuses(code, start, 2, kernels={div: ("f", 1)})
    refuses(code, start, 2, kernels={div: ("f", 3)})
    refuses(code, start, 2, kernels={div: ("arbitrary text", 2)})
    refuses(code, start, 1)
    refuses(code, start, 2, fuel=2)
    refuses(code, start + 1, 2)
    refuses(code, start, 2, reject=1)
    # The outer return, argument values and suffix may not be read as
    # arbitrary internal destinations.
    for body, n in (("56", 1), ("9056", 0), ("9056", 2), ("5f", 0),
                    ("5f56", 0), ("600656", 0), ("605b600656", 0),
                    ("600456", 0), ("80", 0), ("9f", 2), ("01", 1),
                    ("50", 0), ("55", 2), ("7f0001", 0), ("57", 3)):
        refuses(bytes.fromhex("5b5f5ffd5b" + body), 4, n)
    # PUSH data can itself contain a JUMPDEST byte. It never starts code.
    refuses(bytes.fromhex("5b5f5ffd5b605b600656"), 6, 1)
    tail = bytes.fromhex("9056")
    prefix = bytes.fromhex("5b5f5ffd5b")
    for k in range(33):
        encoded = bytes([0x5f+k]) + bytes(k)
        chain = lift_chain.lift(prefix + encoded + tail, 4, 0, 0, {})
        assert chain.steps[0].ops == ((f".literal {k} 0" if k else ".push 0"),)
        if k:
            refuses(prefix + encoded[:-1], 4, 0)
    # Both the starting width and the evolving width are checked.
    limit = lift_chain.WIDTH
    good = prefix + b"\x50" * (limit-1) + tail
    assert lift_chain.lift(good, 4, limit, 0, {}).peak == limit
    refuses(good, 4, limit + 1)
    refuses(prefix + b"\x5f\x50" + good[len(prefix):], 4, limit)


def quotes(code, labels):
    # Label names appear only in the independent expectations. The scanner
    # consumes the linked bytes and independently recovered solver summaries.
    solvers = {k.pc: (k.name, k.arity) for k in lift_kernel.solvers(code)}
    for suffix in ("", "Underlying"):
        tag = "getDy" + suffix
        seq = (tag, "gross" + suffix, "scaled", "getD", "coordinates",
               "solveY", "difference", tag + ".pay")
        chain = lift_chain.lift(code, labels[tag], 8, labels["reject"], solvers)
        assert [s.pc for s in chain.steps] == [labels[k] for k in seq]
        assert [s.dest for s in chain.steps] == [labels[k] for k in seq[1:]] + [None]
        assert [s.width for s in chain.steps] == [8, 10, 10, 15, 11, 9, 5, 3]
        assert [s.kernel for s in chain.steps if s.kernel] == ["invariantD", "solveY"]
        assert chain.peak == 20
        assert f".literal 8 {10**18}" in chain.lean()
        assert ".select" in chain.lean()
        assert chain.steps[-2].ops[-1] == ".swap 1"
        assert chain.steps[-1].ops[-1] == ".bin .sub"
        refuses(code, labels[tag], 8, labels["reject"], {})


TAGS = ("getDy", "getDyUnderlying")


def read_quotes(code, labels):
    kernels = {k.pc: (k.name, k.arity) for k in lift_kernel.solvers(code)}
    return {tag: lift_chain.lift(code, labels[tag], 8, labels["reject"], kernels) for tag in TAGS}


def mutations(code, labels):
    """Keep PCs fixed. Relift even the solver declarations on each changed image."""
    original = read_quotes(code, labels)
    kernels = {k.pc: (k.name, k.arity) for k in lift_kernel.solvers(code)}

    def rejects(bad):
        for tag in TAGS:
            refuses(bad, labels[tag], 8, labels["reject"], kernels)

    # Return from D to a non-JUMPDEST, and separately remove the checked
    # subtraction guard. Neither can be described by the proposed chain.
    back = labels["coordinates"]
    old, new = generate.push(back), generate.push(back + 1)
    assert len(old) == len(new)
    pc = code.index(old, labels["scaled"], back)
    rejects(code[:pc] + new + code[pc+len(old):])
    op, reject, literal = lift.calculation(code, labels["difference"] + 2)
    assert (op, reject) == ("sub", labels["reject"])
    assert code[literal-1:literal+2] == bytes.fromhex("576001")
    rejects(code[:literal-1] + b"\x56" + code[literal:])

    # A different deduction in the shared subroutine and a different fee
    # denominator at each client have the same stack shape as the originals.
    deduction = code[:literal+1] + b"\0" + code[literal+2:]
    denominator = code
    for tag, end in zip(TAGS, ("gross", "grossUnderlying")):
        old, new = generate.push(10**10), generate.push(2 * 10**10)
        pc = code.index(old, labels[tag + ".pay"], labels[end])
        only = read_quotes(code[:pc] + new + code[pc+len(old):], labels)
        assert [key for key in TAGS if only[key] != original[key]] == [tag]
        denominator = denominator[:pc] + new + denominator[pc+len(old):]

    for bad, slot, changed in ((deduction, -2, ".literal 1 0"),
                               (denominator, -1, ".literal 5 20000000000")):
        assert len(bad) == len(code)
        for tag, chain in read_quotes(bad, labels).items():
            before = original[tag]
            assert chain.peak == before.peak
            assert changed in chain.steps[slot].ops
            assert [i for i in range(-len(before.steps), 0)
                    if before.steps[i] != chain.steps[i]] == [slot]
    return deduction, denominator


def fixture(code, labels, previous, name, amount):
    """Bind the byte checks and run the same input through both fresh chains."""
    ns = f"FormalEVM.LiftTests.{name}"
    inv, out = lift_kernel.solvers(code)
    generated = three_math.binding(ns, labels, runtime=code)
    sections = [generated[generated.index("namespace "):], f"""
namespace {ns}
open IR.Auto.FrameProof
set_option maxHeartbeats 16000000
set_option maxRecDepth 64000

{inv.declaration()}
{out.declaration()}

def inputs : List Nat := [10^20,10^8,10^8,2000,4000000,1,0,1000000]
"""]
    # For the selected output coin the unit is 1. Both quotes are exact
    # on that conversion and the extra one-unit deduction stays visible.
    for tag, proposal in read_quotes(code, labels).items():
        pc, bad = labels[tag], labels["reject"]
        underlying = str(tag == "getDyUnderlying").lower()
        checks = "Chain.check, Kernel.check, IR.Checked.label, IR.Checked.finish"
        sections.append(f"""
namespace {tag}
def path : Chain := {proposal.lean()}
def quote := DSL.ThreePool.Math.getDy ⟨10^20,10^8,10^8⟩ 2000 4000000 1 0 1000000 {underlying}

theorem lifted : path.check code {bad} {pc} = true := by
  verify_regions destinations using path, {checks}

theorem run : path.eval (some {amount}) inputs 40 := by
  unfold path
  replay_chain_sample

theorem price (i : EVM.Input) (m : EVM.Bytes) (s : List Nat) (room : s.length + 40 ≤ 1024)
    (ret : Nat) (target : ret ∈ EVM.jumpdests code) :
    Completes code i m s {bad} ret {pc} inputs (some {amount}) :=
  Chain.sound lifted (by rw [destinations]; decide +kernel) target room
    (by simp only [inputs,IR.Checked.words_cons,IR.Checked.words_nil]; decide +kernel) run
""")
        if previous is None:
            sections.append("""
theorem agrees : path.eval quote inputs 40 := by
  have h : quote = some 999595004023622628 := by decide +kernel
  exact h.symm ▸ run
""")
        else:
            # Even the stale chain references the NEW D/y bindings. Its
            # refusal must result from the actual arithmetic edit.
            sections.append(f"""
def stale : Chain := {previous[tag].lean()}
theorem changed : stale.check code {bad} {pc} = false ∧ ∀ budget, ¬ path.eval quote inputs budget := by
  constructor
  · verify_regions destinations using stale, {checks}
  · exact Chain.counterexample (by decide +kernel)
""")
        sections.append(f"""#print axioms price
#print axioms {"changed" if previous else "agrees"}
end {tag}
""")
    if previous is None:
        sections.append("""
-- Failure before D, failure in D and an inconclusive probe.
example : getDy.path.eval none [2^256-1,10^8,10^8,2000,4000000,1,0,1000000] 40 := by
  unfold getDy.path
  replay_chain_sample
example : getDy.path.eval none [10^20,0,10^8,2000,4000000,1,0,1000000] 40 := by
  unfold getDy.path
  replay_chain_sample
example : getDy.path.probe [10^20,0,10^8,2000,4000000,1,0,1000000] = .failed := by decide +kernel
example : getDy.path.probe [] = .unknown := by decide +kernel

-- An added domain restriction must be established even when the result
-- would otherwise satisfy every continuation.
def restricted : Kernel := { invariantD with
  accepts := fun args => args.head? ≠ some 0
  certified := by
    intro i m tail ret args valid space width words _
    exact invariantD.certified valid space width words (by trivial) }
example : ¬ restricted.eval 1 [0,2,3,4,1] True (fun _ => True) := by
  intro h
  exact h.2.2.2.1 rfl
example : ¬ (Chain.call restricted 1 (.exit 1 [])).eval (some 0) [0,2,3,4,1] 40 := by
  intro h
  exact h.2.2.2.1 rfl
""")
    return "\n".join(sections) + f"\nend {ns}\n"


def source():
    # Keep replay small. The Python tests also inspect the full runtime.
    image = generate.Image()
    image.emit("reject: DEST 0 0 REVERT")
    three_math.emit_quote(image)
    three_math.emit_d(image)
    three_math.emit_y(image)
    code, labels = image.link(), image.labels
    deduction, denominator = mutations(code, labels)
    old = read_quotes(code, labels)
    return "\n".join([
        "import FormalEVM.ThreePool.Math.Kernel",
        "import FormalEVM.IR.Auto.ChainProbe",
        "import FormalEVM.IR.Auto.ChainSample",
        fixture(code, labels, None, "Baseline", 999595004023622628),
        fixture(deduction, labels, old, "NoDeduction", 999595004023622629),
        fixture(denominator, labels, old, "HalfFee", 999795003024027514),
    ])


def replay():
    import verify

    subprocess.run(["lake", "build", "FormalEVM.ThreePool.Math.Kernel",
                    "FormalEVM.IR.Auto.ChainProbe", "FormalEVM.IR.Auto.ChainSample"],
                   cwd=ROOT, check=True)
    verify.WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=verify.WORK) as folder:
        src = Path(folder) / "QuoteProbes.lean"
        src.write_text(source())
        env = verify.environment(folder)

        def run(*cmd):
            p = subprocess.run(cmd, cwd=ROOT, env=env, text=True, capture_output=True)
            if p.returncode:
                raise RuntimeError(p.stdout + p.stderr)
            return p.stdout

        checked = run("lean", "--trust=0", f"--root={folder}", "-o", src.with_suffix(".olean"), src)
        expected = {f"FormalEVM.LiftTests.{case}.{tag}.{thm}"
                    for case in ("Baseline", "NoDeduction", "HalfFee") for tag in TAGS
                    for thm in ("price", "agrees" if case == "Baseline" else "changed")}
        for name, axioms in re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", checked, re.M):
            if set(axioms.split(", ")) - verify.ALLOWED:
                raise RuntimeError(f"unexpected axioms in {name}: {axioms}")
            expected.remove(name)
        if expected:
            raise RuntimeError(f"missing theorems {sorted(expected)}\n{checked[:1000]}")
        if "replaying QuoteProbes" not in run("leanchecker", "-v", "QuoteProbes").splitlines():
            raise RuntimeError("missing quote replay")
    print("Lean replayed two baseline prices and four concrete mismatches on relifted bytes.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true", help="check concrete EVM returns and refute the stale DSL")
    args = parser.parse_args()
    synthetic()
    rt, labels, _ = three_pool.runtime()
    quotes(rt, labels)
    mutations(rt, labels)
    for reject in (0, 31, 257):
        image = generate.Image()
        image.emit("0 " * reject + "reject: DEST 0 0 REVERT")
        three_math.emit_y(image)
        three_math.emit_quote(image)
        three_math.emit_d(image)
        code = image.link()
        quotes(code, image.labels)
        mutations(code, image.labels)
    print("Checked repeated internal calls, 33 PUSH widths, refusals and both quotes in 4 layouts.")
    if args.replay:
        replay()

"""Exercise the untrusted pure-chain scanner without invoking Lean."""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from backend import checked, generate, lift_chain, lift_kernel, three_math, three_pool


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


if __name__ == "__main__":
    synthetic()
    quotes(*three_pool.runtime()[:2])
    for reject in (0, 31, 257):
        image = generate.Image()
        image.emit("0 " * reject + "reject: DEST 0 0 REVERT")
        three_math.emit_y(image)
        three_math.emit_quote(image)
        three_math.emit_d(image)
        quotes(image.link(), image.labels)
    print("Checked repeated internal calls, 33 PUSH widths, refusals and both quotes in 4 layouts.")

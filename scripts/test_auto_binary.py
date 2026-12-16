"""Binary quotients, capacity guards, width boundaries and modified bytecode."""
from pathlib import Path
from tempfile import TemporaryDirectory

from test_auto import WORK, parse, sample, trial
from test_auto_branches import ops
from backend.auto_stack import binary_bounds, capacity_plan, wide_radices


INPUT = b"""contract Binary {
  external view assess(a: Nat, b: Nat) {
    require a <= 2^80 - 1
    require b < 2^160
    return a * b / 2^72
  }
}"""


# The strict guard exposes the update equation late in symbolic execution.
# The proof must still match the commuted sum under the division.
STRICT = b"""contract Capacity {
  state used: Nat
  invariant used < 2^128
  external consume(n: Nat) {
    require n < 2^128 - used
    used += n
    return (used + n) / 2^64
  }
}"""


def shifted(image):
    # Deliberately leave selectors, jumps and stack effects unchanged.
    code = bytearray(image.runtime)
    pc, = [i for i, op in ops(code, image.starts[0])
           if op == 0x1c and code[i-2:i] == bytes([0x60, 72])]
    code[pc-1] -= 1
    image.runtime = bytes(code)


def capacity_widths():
    """The old scalar needs a prior bound. Never infer it from the test."""
    x, n = ("scalar", "held"), ("arg", 0)

    def fuse(k, bounds):
        test = ("le", n, ("sub", ("lit", 2**k-1), x))
        return capacity_plan({"held": 0}, test, {"held": ("add", x, n)}, [], 23, bounds, ())

    assert fuse(255, {x: 2**255-1})
    assert not fuse(255, {x: 2**255})
    assert not fuse(255, {})
    assert not fuse(256, {x: 0})


def preflight(base):
    n, total = ("arg", 0), ("add", ("arg", 0), ("scalar", "held"))
    tests = [("lt", total, ("lit", 2**255)), ("le", n, ("lit", 2**80-1))]
    other = [("le", total, ("lit", 2**255)), ("lt", n, ("lit", 2**80-1)),
             ("le", total, ("lit", 2**256-1))]
    assert binary_bounds(tests + other) == dict(zip(tests, (255, 80)))

    def shifts(image, bits):
        return [i for i, op in ops(image.runtime, image.starts[0])
                if op == 0x1c and image.runtime[i-2:i] == bytes([0x60, bits])]

    def verify(label, raw, bits):
        tag = parse(raw)["selectors"][0]
        failures = {tag: [(2**bits,)]}
        image = trial(base / label, label, raw, failures=failures)
        # Reject oversized inputs before SLOAD. A second check must
        # validate the actual sum even when each operand fits alone.
        first, second = shifts(image, bits)
        body = [op for i, op in ops(image.runtime, first) if i < second]
        assert body.index(0x57) < body.index(0x54) < body.index(0x01)
        return failures

    def corrupt(image):
        # Narrow only the sum test, preserving the first calldata check.
        code = bytearray(image.runtime)
        _, second = shifts(image, 128)
        code[second-1] -= 1
        image.runtime = bytes(code)

    strict = verify("strict-preflight", STRICT, 128)
    verify("inclusive-preflight", sample("curves/Boundary"), 112)
    trial(base / "wrong-sum", "Invalid shifted sum guard", STRICT, failures=strict,
          fault=corrupt, reject=True, reason="unsolved goals")


def shrink_limit(image):
    # The opcode structure remains valid. A prior x < 2^255 cannot justify
    # testing x+n against 2^254, even with a matching deployment suffix.
    code = bytearray(image.runtime)
    pc = code.index(b"\x17\x60\xff\x1c", image.starts[0])
    code[pc+2] = 254
    image.runtime = bytes(code)


def main():
    capacity_widths()
    divisors = [0, 1, 100, 128, 256, 2**72, 2**72-1, 2**255, 2**256]
    assert wide_radices(("div", ("arg", 0), ("lit", d)) for d in divisors) == {256, 2**72, 2**255}
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        base = Path(tmp)
        preflight(base)
        image = trial(base/"good", "Mixed inclusive and strict bounds", INPUT)
        body = [op for _, op in ops(image.runtime, image.starts[0])]
        assert body.count(0x1c) == 3 and 0x17 in body and 4 not in body
        trial(base/"bad", "Changed quotient shift", INPUT, fault=shifted, reject=True)
        strict = trial(base/"strict", "Strict capacity and commuted numerator", STRICT)
        assert b"\x17\x60\x80\x1c" in strict.runtime
        unconstrained = STRICT.replace(b"  invariant used < 2^128\n", b"")
        direct = trial(base/"prior", "Missing prior bound", unconstrained)
        assert b"\x17\x60\x80\x1c" not in direct.runtime
        widest = STRICT.replace(b"2^128", b"2^255")
        trial(base/"width", "Bounded sum at 255 bits", widest)
        trial(base/"narrow", "Wrong assumed bound", widest, fault=shrink_limit, reject=True)
        full = STRICT.replace(b"2^128", b"2^256").replace(b"n < 2^256", b"n <= 2^256 - 1")
        direct = trial(base/"full", "Unrestricted sum needs the full-word guard", full)
        assert 0x17 not in (op for _, op in ops(direct.runtime, direct.starts[0]))


if __name__ == "__main__":
    main()

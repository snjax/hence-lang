"""Untrusted execution budgets for the Auto bytecode prover.

Use the cap at each Reached step, including cold storage and the dispatch
allowance. Lean still has to validate the selected limit on every path.
"""
from graphlib import CycleError, TopologicalSorter


_REJECT = bytes.fromhex("5b5f5ffd")
_FIXED = {
    0x01: 3, 0x02: 5, 0x03: 3, 0x04: 5, 0x06: 5, 0x09: 8,
    0x10: 3, 0x11: 3, 0x14: 3, 0x15: 3, 0x16: 3, 0x17: 3,
    0x19: 3, 0x1b: 3, 0x1c: 3, 0x33: 2, 0x35: 3, 0x50: 2,
    0x54: 2100, 0x55: 22100, 0x5b: 1,
}


def _decode(code):
    # Scan even the dispatcher. A byte 5b inside any PUSH is never a target.
    after = {}
    pc = 0
    while pc < len(code):
        op = code[pc]
        end = pc + 1 + (op - 0x5f if 0x60 <= op <= 0x7f else 0)
        if end > len(code):
            raise ValueError(f"truncated Auto PUSH at {pc}")
        after[pc] = end
        pc = end
    # Auto can omit STOP after the last write.
    after[pc] = pc
    return after


def _entry(code, after, pc, method):
    if pc not in after or pc == len(code):
        raise ValueError(f"invalid Auto method start at {pc}")
    cap = 235
    for j, ty in enumerate(method["inputs"]):
        if ty in ("uint", "uintHi", "uintLo"):
            continue
        width = {"bool": 1, "address": 160}.get(ty)
        if width is None or pc + 9 > len(code):
            raise ValueError(f"invalid Auto ABI screen at {pc}")
        target = code[pc+7]
        if (target not in after or not code.startswith(_REJECT, target)
                or code[pc:pc+9] != bytes((0x60, 4+32*j, 0x35, 0x60, width, 0x1c, 0x60, target, 0x57))):
            raise ValueError(f"invalid Auto ABI screen at {pc}")
        pc += 9
        cap += 25
    return pc, cap


def _memory(words):
    return 3*words + words*words//512


def _paths(code, after, entries):
    # Only consecutive literals (or MSIZE) are relevant to immediate jumps
    # and memory ranges. Branch joins cannot depend on a predecessor's literals.
    todo = [(pc, 0, ()) for pc, _ in entries]
    state, charge, edges = {}, {}, {}
    while todo:
        pc, words, args = todo.pop()
        op = code[pc] if pc < len(code) else 0
        if op == 0x5b:
            args = ()
        if pc in state:
            if state[pc] != (words, args):
                raise ValueError(f"inconsistent Auto gas paths at {pc}")
            continue
        state[pc] = words, args
        end = after[pc]
        successors, literals = (end,), ()
        if op == 0:
            cost, successors = 0, ()
        elif op in _FIXED:
            cost = _FIXED[op]
        elif 0x80 <= op <= 0x9f:
            cost = 3
        elif 0x5f <= op <= 0x7f:
            cost = 2 if op == 0x5f else 3
            literals = (*args[-1:], int.from_bytes(code[pc+1:end], "big"))
        elif op in (0x56, 0x57):
            if not args or args[-1] not in after or not code.startswith(b"\x5b", args[-1]):
                raise ValueError(f"invalid Auto jump at {pc}")
            cost, successors = (8, (args[-1],)) if op == 0x56 else (10, (end, args[-1]))
        elif op == 0x59:
            if not (code.startswith(b"\x52", end) or code.startswith(b"\x5f\xf3", end)):
                raise ValueError(f"unexpected Auto MSIZE at {pc}")
            cost, literals = 2, (32*words,)
        elif op == 0x52:
            if not args or args[-1] != 32*words:
                raise ValueError(f"expected append-only Auto memory at {pc}")
            cost = 3 + _memory(words+1) - _memory(words)
            words += 1
        elif 0xa0 <= op <= 0xa4 or op in (0xf3, 0xfd):
            if len(args) != 2 or sum(args) != 32*words:
                raise ValueError(f"invalid Auto payload at {pc}")
            if op in (0xf3, 0xfd):
                cost, successors = 0, ()
            else:
                cost = 375*(1 + op-0xa0) + 8*args[0]
        else:
            raise ValueError(f"unsupported Auto opcode {op:#x} at {pc}")
        charge[pc], edges[pc] = cost, successors
        todo.extend((dst, words, literals) for dst in successors)

    # Successors are prerequisites. Price each suffix once, including shared
    # errors before the method and repeated targets of conditional branches.
    longest = {}
    try:
        for pc in TopologicalSorter(edges).static_order():
            longest[pc] = charge[pc] + max((longest[d] for d in edges[pc]), default=0)
    except CycleError as e:
        raise ValueError("cyclic Auto gas path") from e
    return longest


def _mixed_tail(pc, access, after):
    # auto_mixed.arm consumes three operands before the indexed block. Only
    # calldata operands need two instructions (PUSH offset, CALLDATALOAD).
    for kind, _ in (access.value, access.left, access.right):
        pc = after[pc]
        if kind == "arg":
            pc = after[pc]
    if access.debit:
        # readForUpdate + charge, or joined with a retained stack + JUMPDEST.
        return pc + (40 if access.skip_maximum else 30), 30000
    return pc + 69, 72000


def limits(image, methods, *, indexed=None, mixed=False) -> list[int]:
    """Propose a frame gas cap per method, in declaration order."""
    code = image.runtime
    if not 0 < len(code) <= 24576:
        raise ValueError("Auto gas requires deployed code within the EIP-170 limit")
    after = _decode(code)
    entries = [_entry(code, after, pc, m) for pc, m in zip(image.starts, methods, strict=True)]
    longest = _paths(code, after, entries)
    # Pricing the full graph already covers lookup, reservation, denial and
    # both branches of skipMaximum. Mixed writers additionally relax Reached
    # to an absolute budget at the continuation in auto_mixed.tail.
    fees = [cap + longest[pc] for pc, cap in entries]
    if indexed is None:
        if mixed:
            raise ValueError("mixed Auto gas needs the indexed accesses")
        return fees
    for j, ((pc, _), access) in enumerate(zip(entries, indexed, strict=True)):
        if mixed and access is not None and access.value is not None:
            dst, start = _mixed_tail(pc, access, after)
            if dst not in longest:
                raise ValueError(f"invalid indexed Auto continuation at {dst}")
            fees[j] = max(fees[j], start + longest[dst])
    return fees


if __name__ == "__main__":
    import unittest
    from types import SimpleNamespace

    def sample(code, *inputs):
        image = SimpleNamespace(runtime=bytes.fromhex(code), starts=[0])
        return limits(image, [{"inputs": inputs}])[0]

    class AutoGas(unittest.TestCase):
        def test_results(self):
            self.assertEqual(sample("33 5f52 595ff3"), 235+2+12)
            self.assertEqual(sample("600435 5f52 60205ff3"), 235+6+13)
            self.assertEqual(sample("5f54 6002 02 5f55"), 235+2+2100+3+5+2+22100)

        def test_screens(self):
            code = "60243560a01c601357 60443560011c601357 00 5b5f5ffd"
            self.assertEqual(sample(code, "uint", "address", "bool"), 235+2*25)
            with self.assertRaises(ValueError):
                sample(code, "uint", "bool", "address")

        def test_branches(self):
            image = SimpleNamespace(runtime=bytes.fromhex("5b5f5ffd 3360005700 5f5460005700"),
                                    starts=[9, 4, 9])
            self.assertEqual(limits(image, [{"inputs": []}]*3), [235+2102+18, 235+2+18, 235+2102+18])
            self.assertEqual(sample("3360055700 5b5f5fa05b5f5ffd"), 235+15+5+375+5)
            self.assertEqual(sample("600456 ff 5b 00"), 235+3+8+1)
            # Both outcomes go to the same JUMPDEST. Do not enumerate 2^1000 paths.
            dag = "".join(f"3361{6*i+5:04x}575b" for i in range(1000))
            self.assertEqual(sample(dag+"00"), 235+16*1000)

        def test_typed(self):
            # Argument words, branch, successful STOP, error handler.
            for n in (1, 2, 9, 23):
                payload = "63deadbeef" + "5952"*n
                size = 32*n - 28
                footer = (f"60{size:02x}" if size < 256 else f"61{size:04x}") + "601cfd"
                code = "5f"*(n-1) + f"3360{n+4:02x}57005b" + payload + footer
                self.assertEqual(sample(code), 235 + 2*(n-1) + 15 + 1 + 3 + 8*n + n*n//512 + 6)

        def test_events(self):
            topic = "7f" + "5b"*32
            # The return word crosses the first quadratic memory threshold.
            first = "5952"*22 + topic + "6102c05fa1"
            second = topic + "5f6102c0a2"
            response = "595260206102c0f3"
            self.assertEqual(sample("5f"*24 + first + second + response),
                             235 + 24*2 + 22*8 + 8 + 750 + 8*704 + 8 + 1125 + 9 + 6)

        def test_reject(self):
            for code in ("61ff", "ff", "5b600056", "600456615b00", "5b3360005700", "335700", "3360065700615b00",
                         "3360045700", "5f5260405ff3", "60205fa1", "60505200",
                         "00"*24577):
                with self.subTest(code=code[:20]), self.assertRaises(ValueError):
                    sample(code)
            with self.assertRaises(ValueError):
                limits(SimpleNamespace(runtime=b"\x60\x00", starts=[1]), [{"inputs": []}])

    unittest.main()

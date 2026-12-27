#!/usr/bin/env python3
"""`else invalid` in the source and the instruction INVALID in the code belong together.

    python3 -B scripts/test_core_invalid.py [--case TEXT]

Our compiler never writes INVALID for a reason. So it compiles a source with the text "invalid" in the place of the word, and
the test puts INVALID where the code would revert with this text. The other cases are wrong in one point, and each has to be
refused because a condition of the proof is open.
"""
import argparse
import hashlib
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "scripts"), str(ROOT)]
import core
import test_core_malicious as malicious
from backend.core.evm import disassemble

CELLS = """contract Cells {
  state last: uint256
  state total: uint256

  external put(i: uint256, v: uint256) {
    require i < 5 else invalid
    require v < 100 else "large"
    last = i
    total = v
  }
  external ratio(a: uint256, b: uint256): uint256 {
    require b > 0 else invalid
    return a / b
  }
}
"""
# the failure is known only after the answer of another contract
QUOTES = """interface IFeed { view price(): uint256 }
contract Quotes {
  endpoint Feed using IFeed
  state feed: Feed
  constructor(f: Feed) { feed = f }
  external view quote(n: uint256): uint256 {
    let p = call feed.price()
    require p > 0 else invalid
    return n / p
  }
}
"""
FOUNDED = """contract Founded {
  state limit: uint256
  constructor(n: uint256) {
    require n > 0 else invalid
    limit = n
  }
  abi { view limit }
}
"""
INVALID, NOTHING = b"\xfe", b"\x5f\x5f\xfd"


def blocks(code, text):
    """Where code begins that reverts with this text. The word is pushed whole, or without its last bits and shifted."""
    word, start, last, out = int.from_bytes(text.encode().ljust(32, b"\0"), "big"), None, (0, 0), []
    for pc, name, value in disassemble(code):
        if name == "jumpdest":
            start = pc + 1
        if name.startswith("push"):
            last = last[1], value or 0
        if word in (last[1], last[0] << last[1] if name == "shl" else 0):
            out.append(start)
    if not out:
        raise RuntimeError(f"no revert with {text!r}")
    return out


def put(places, new):
    def change(code):
        for at in places(code):
            code = code[:at] + new + code[at + len(new):]
        return code
    return change


def end(text, new):
    return put(lambda code: blocks(code, text), new)


def limit(old, new):
    """Another constant in the first test of the argument."""
    def change(code):
        at = code.index(bytes([0x60, old, 0x81, 0x10]))
        return code[:at + 1] + bytes([new]) + code[at + 2:]
    return change


def early(code):
    """The block behind the test of calldata and ether."""
    return [pc + 1 for pc, name, _ in disassemble(code) if name == "jumpdest" and code[pc + 1:pc + 4] == NOTHING][:1]


LOST, TRAP = end("invalid", INVALID), end("trap", INVALID)
FIRST, SECOND = "    require i < 5 else invalid\n", "    require v < 100 else \"large\"\n"
# name, source, changes of the code, whether it verifies
CASES = [
    ("INVALID where the source says so", CELLS, [LOST], True),
    ("INVALID after a call where the source says so", QUOTES, [LOST], True),
    # Give the exception a distinct marker so layout and shared revert blocks do not matter.
    ("INVALID in one method and a text in the other", CELLS.replace("5 else invalid", '5 else "invalid"'),
     [TRAP], True),
    ("the code reverts without data instead", CELLS, [end("invalid", NOTHING)], False),
    ("the code reverts with a text instead", CELLS, [], False),
    ("the code reverts without data after a call instead", QUOTES, [end("invalid", NOTHING)], False),
    ("the source has a text", CELLS.replace("5 else invalid", '5 else "invalid"'), [LOST], False),
    ("the source has no reason", CELLS.replace("5 else invalid", "5"), [LOST], False),
    ("the source has no reason in any method", CELLS.replace(" else invalid", ""), [LOST], False),
    ("the code accepts one more", CELLS, [LOST, limit(5, 6)], False),
    ("the code accepts one less", CELLS, [LOST, limit(5, 4)], False),
    ("another reason ends with INVALID too", CELLS, [LOST, end("large", INVALID)], False),
    ("short calldata ends with INVALID too", CELLS, [LOST, put(early, INVALID)], False),
    # with both numbers too large the source says "large", and the code has looked at the other one first
    ("the source fails for another reason first", CELLS.replace(FIRST + SECOND, SECOND + FIRST), [LOST], False),
    ("a constructor that ends with INVALID", FOUNDED, [LOST], False),
]


def package(source, changes, folder):
    """The files of the compiler for the source with texts, with these changes of the code."""
    folder.mkdir()
    texts, wanted = folder / "texts.hence", folder / "wanted.hence"
    original = CELLS if "contract Cells" in source else source
    if TRAP in changes:
        texts.write_text(source.replace("else invalid", 'else "trap"'))
    else:
        texts.write_text(original.replace("else invalid", 'else "invalid"'))
    wanted.write_text(source)
    out = folder / "package"
    malicious.compiled(texts, out, malicious.Attack("none"), [])
    creation, runtime = (bytes.fromhex((out / f"{x}.hex").read_text().strip().removeprefix("0x")) for x in ("creation", "runtime"))
    if "contract Founded" in source:
        new, code = runtime, creation
        for change in changes:
            code = change(code)
    else:
        new = runtime
        for change in changes:
            new = change(new)
        assert creation.count(runtime) == 1 and len(new) == len(runtime)
        code = creation.replace(runtime, new)
    hints = json.loads((out / "hints.json").read_text())
    for name, data in ("creation", code), ("runtime", new):
        (out / f"{name}.hex").write_text("0x" + data.hex() + "\n")
        hints[name]["sha256"] = hashlib.sha256(data).hexdigest()
    (out / "hints.json").write_text(json.dumps(hints))
    (out / "source.hence").write_text(source)
    return wanted, out


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--case", default="")
    args = parser.parse_args()
    core.tactics("compiled")
    wrong = 0
    with TemporaryDirectory(prefix="hence-invalid-") as tmp:
        for i, (name, source, changes, good) in enumerate(CASES):
            if args.case not in name:
                continue
            wanted, out = package(source, changes, Path(tmp) / str(i))
            try:
                report = core.verify(wanted, out, core.BLOCK, [])
                reason, said = None, json.dumps([m.get("reverts", m) for m in report["methods"]])
            except core.Rejected as exc:
                reason, said = exc.reason, " | ".join(f"{r.get('method')} {r.get('path')}: {' '.join(str(r.get('goal')).split())[:160]}" for r in exc.open)
            right = (reason is None) if good else reason == "condition"
            wrong += not right
            print(f"{'ok   ' if right else 'WRONG'} {name}: {reason or 'verified'}, {said[:900]}", flush=True)
    print(f"{sum(args.case in c[0] for c in CASES)} packages, {wrong} wrong")
    return wrong > 0


if __name__ == "__main__":
    sys.exit(main())

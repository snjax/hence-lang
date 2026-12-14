"""Replay first-use, shared and wide error labels, including a corrupted edge."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from test_auto import trial
from verify_auto import ROOT, WORK, parse

sys.path.insert(0, str(ROOT))
from backend.auto import compile_ast


# An old client still calls take. A new client uses consume. The
# release method has the same implementation except for its error.
ALIASES = b"""
contract Switch {
  state held: Nat
  error Limit(Nat)
  error Closed(Nat)
  constructor() { held = 420 }
  external view available() = held

  external take(n: Nat) {
    require n <= held else Limit(n)
    held -= n
  }
  external release(n: Nat) {
    require n <= held else Closed(n)
    held -= n
  }
  external consume(amount: Nat) {
    require amount <= held else Limit(amount)
    held -= amount
  }
}
"""


# The terminal arm is short enough to fit a compact dispatcher. Its
# sibling emits six distinct 32-byte words before the typed exit pad.
WIDE = b"""
contract Window {
  state count: Nat
  event Bounds(Nat, Nat, Nat, Nat, Nat, Nat)
  error Limit(Nat)
  external view available() = count
  external set(n: Nat) {
    require n <= count else Limit(n)
    count = n
    emit Bounds(""" + b", ".join(str(2**249 + j).encode() for j in range(6)) + b""")
  }
}
"""


def wide(folder):
    image = trial(folder/"wide", "Typed edge past byte 255", WIDE, router="local")
    assert image.terminal == 0
    pc = image.starts[1]
    while image.runtime[pc] != 0x57:
        op = image.runtime[pc]
        pc += 1 + (op - 0x5f if 0x60 <= op <= 0x7f else 0)
    target = int.from_bytes(image.runtime[pc-2:pc], "big")
    assert image.runtime[pc-3] == 0x61 and target > 255 and image.runtime[target] == 0x5b


def main():
    WORK.mkdir(exist_ok=True)
    data = parse(ALIASES)
    with TemporaryDirectory(dir=WORK) as tmp:
        folder = Path(tmp)
        wide(folder)
        for mode in ("local", None):
            base = "local" if mode else "indexed"
            shared = trial(folder/base, base+" selector aliases", ALIASES, router=mode)
            unshared = compile_ast(data, router=mode, fast_guards=False)
            assert len(shared.runtime) < len(unshared.runtime)
            assert shared.entries[1] == shared.entries[3] != shared.entries[2]
            assert shared.starts[1] == shared.starts[3] != shared.starts[2]
            if mode:
                assert shared.terminal == 0
            print("Unshared", len(unshared.runtime), "bytes", flush=True)

        # Keep a well-formed header and all destinations unchanged except
        # for a typed branch to the other *valid* same-arity error.
        def relabel(image):
            b, c = image.starts[1], image.starts[2]
            size = image.entries[2] - 1 - b
            first, second = image.runtime[b:b+size], image.runtime[c:c+size]
            diff, = [j for j, (x, y) in enumerate(zip(first, second)) if x != y]
            assert first[diff-1] == 0x60 and first[diff+1] == 0x57
            assert image.runtime[first[diff]] == image.runtime[second[diff]] == 0x5b
            code = bytearray(image.runtime)
            code[c+diff] = first[diff]
            image.runtime = bytes(code)

        trial(folder/"relabel", "Valid but wrong type of error", ALIASES,
              router="local", fault=relabel, reject=True, reason="errorBlock code")


if __name__ == "__main__":
    main()

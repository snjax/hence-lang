"""Changed code with absurd lengths and offsets. The checker must name the instruction and must not crash.

    python3 -B scripts/test_core_lengths.py

A changed opcode can turn any constant into a length. The symbolic executor knows it as a number of up to
256 bits, and nothing may go through that many words. The first case is the image that once overflowed the
stack: SHL became KECCAK256.

Branches in a row multiply the paths. A constructor or a method with 40 of them has more than anybody can prove, and the checker has
to say so at once, before it proves the other methods. More than a hundred paths are no problem.
"""
from functools import partial
import json
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "untrusted"), str(ROOT / "scripts")]
from core_suite import DRIVER, FAST, accept, instructions, invoke, need, parallel, read_hex, write_image
from test_core_hidden import JUMP, JUMPDEST, altered, detours, longer, push

METHOD, CALL = ROOT / "examples/auto/Limits.hence", ROOT / "examples/core/external/OpenShop.hence"
SHIFT = ROOT / "tests/core/small/NestedOffer.hence"
HUGE = 2**256 - 32
DEAR, LONG = "costs more gas than a transaction can have", "of more than 8192 bytes"
CROWD = "more than 8192 paths through it, and the engine proves each of them on its own"
ZERO, POP, JUMPI = b"\x5f", b"\x50", b"\x57"
VIEW = b"\x30\x5a\xfa" + POP  # ADDRESS, GAS, STATICCALL
# The code of each detour and what the rejection says. None: it must verify.
RANGES = {
    "a hash of 256 words": (push(8192) + ZERO + b"\x20" + POP, None),
    "a hash of 257 words": (push(8224) + ZERO + b"\x20" + POP, LONG),
    "a huge hash": (push(HUGE) + ZERO + b"\x20" + POP, DEAR),
    "a hash far away": (push(32) + push(HUGE) + b"\x20" + POP, DEAR),
    "a huge copy of the calldata": (push(HUGE) + ZERO + ZERO + b"\x37", DEAR),
    "a huge copy of the code": (push(HUGE) + ZERO + ZERO + b"\x39", DEAR),
    "a huge log": (push(HUGE) + ZERO + b"\xa0", DEAR),
    "a huge answer": (push(HUGE) + ZERO + b"\xf3", DEAR),
    "a huge reason": (push(HUGE) + ZERO + b"\xfd", DEAR),
    "a load far away": (push(HUGE) + b"\x51" + POP, DEAR),
    "a store far away": (ZERO + push(HUGE) + b"\x52", DEAR),
}
CALLS = {
    "no call": (b"", None),
    "a call with an answer of 257 words": (push(8224) + ZERO * 3 + VIEW, LONG),
    "a call with a huge answer": (push(HUGE) + ZERO * 3 + VIEW, DEAR),
    "a call with an answer far away": (push(32) + push(HUGE) + ZERO * 2 + VIEW, DEAR),
    "a call with huge arguments": (ZERO * 2 + push(HUGE) + ZERO + VIEW, DEAR),
    "a call with arguments far away": (ZERO * 2 + push(32) + push(HUGE) + VIEW, DEAR),
}


def before_call(package):
    """Detours that begin where the code pushes the selector for its first call, behind the lock."""
    creation, runtime = (read_hex(package / f"{k}.hex") for k in ("creation", "runtime"))
    places = list(instructions(runtime))
    call = next(pc for pc in places if runtime[pc] in (0xf1, 0xfa))
    at = max(pc for pc in places if pc < call and runtime[pc] == 0x63)
    # The five bytes of PUSH4 have room for PUSH2, JUMP and JUMPDEST.
    start = runtime[:at] + push(len(runtime), 2) + JUMP + JUMPDEST + runtime[at + 5:] + JUMPDEST
    return {name: longer(creation, runtime, start + body + runtime[at:at + 5] + push(at + 4) + JUMP)
            for name, (body, _) in CALLS.items()}


def forks(branches, at):
    """Branches in a row for code that is put at AT. Each asks for another bit of the caller, and both ways go on at the same place."""
    code = b""
    for bit in range(branches):
        ask = b"\x33" + push(bit, 1) + b"\x1c" + push(1) + b"\x16"  # CALLER, SHR, AND
        code += ask + push(at + len(code) + len(ask) + 4, 2) + JUMPI + JUMPDEST
    return code


def crowded(good, folder, branches):
    """A constructor written by hand for a contract that begins with an empty state. N branches make 2^N paths."""
    shutil.copytree(good, folder)
    runtime, code = read_hex(good / "runtime.hex"), forks(branches, 0)
    # The rest refuses ether and returns the runtime, which begins behind it.
    fail = len(code) + 18
    code += b"\x34" + push(fail, 2) + JUMPI + push(len(runtime), 2) + push(fail + 4, 2) + ZERO + b"\x39" + push(len(runtime), 2) + ZERO + b"\xf3"
    need(len(code) == fail, "the constructor has another length")
    write_image(folder, runtime=runtime, creation=code + JUMPDEST + ZERO + ZERO + b"\xfd" + runtime)
    hints = json.loads((folder / "hints.json").read_text())
    hints["creation"]["runtimeOffset"] = fail + 4
    (folder / "hints.json").write_text(json.dumps(hints))
    return folder


def judge(name, says, source, folder):
    data = invoke(DRIVER, "verify", source, folder, *FAST)
    if says is None:
        need(data["status"] == "verified", f"'{name}' was rejected: {data}")
        return print(f"Verified '{name}'\n", end="", flush=True)
    goals = [row["goal"] for row in data.get("open", [])]
    need(data["status"] == "rejected" and any(goal.endswith(says) for goal in goals), f"'{name}' has no such reason: {data}")
    print(f"Rejected '{name}' ({data['reason']}): {goals[0]}\n", end="", flush=True)


def main():
    (ROOT / ".work").mkdir(exist_ok=True)
    with TemporaryDirectory(dir=ROOT / ".work", prefix="lengths-") as tmp:
        good = {source: Path(tmp) / source.stem for source in (METHOD, CALL, SHIFT)}
        for source, package in good.items():
            accept(DRIVER, "build", source, package)
        jobs = []
        creation, runtime = (read_hex(good[SHIFT] / f"{k}.hex") for k in ("creation", "runtime"))
        # A shift behind PUSH15 and PUSH1.
        at = next(pc for pc in instructions(runtime) if runtime[pc] == 0x1b and runtime[pc - 2] == 0x60 and runtime[pc - 18] == 0x6e)
        new = runtime[:at] + b"\x20" + runtime[at + 1:]
        folder = Path(tmp) / "shift"
        shutil.copytree(good[SHIFT], folder)
        write_image(folder, runtime=new, creation=creation.replace(runtime, new))
        jobs.append(("a hash instead of a shift", DEAR, SHIFT, folder))
        method, images = detours(good[METHOD], lambda at, back: {k: body + push(back) + JUMP for k, (body, _) in RANGES.items()})
        cases = [(METHOD, method, k, v, RANGES[k][1]) for k, v in images.items()]
        # The body begins behind a JUMPDEST.
        _, images = detours(good[METHOD], lambda at, back: {"a method with 40 branches": forks(40, at + 1) + push(back) + JUMP})
        cases += [(METHOD, method, k, v, CROWD) for k, v in images.items()]
        cases += [(CALL, "buy(uint256)", k, v, CALLS[k][1]) for k, v in before_call(good[CALL]).items()]
        for source, method, name, image, says in cases:
            jobs.append((name, says, source, altered(good[source], Path(tmp) / f"{len(jobs)}", method, image)))
        for branches, says in (7, None), (40, CROWD):
            jobs.append((f"a constructor with {branches} branches", says, METHOD, crowded(good[METHOD], Path(tmp) / f"{len(jobs)}", branches)))
        parallel([partial(judge, *job) for job in jobs], 3)
    print(f"{len(jobs)} images with long ranges or many paths OK")


if __name__ == "__main__":
    main()

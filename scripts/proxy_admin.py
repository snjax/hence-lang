"""Replay the administrator blocks of the proxy at their linked locations."""
import argparse
from pathlib import Path
import re

from account_proxy import Config
from segments import SHAPES, boundaries, segment

ROOT = Path(__file__).resolve().parents[1]
TARGET = ROOT / "FormalEVM/IR/Auto/ProxyAdmin.lean"
BEGIN = "-- BEGIN scripts/proxy_admin.py\n"
END = "-- END scripts/proxy_admin.py\n"


def layout(code):
    """Find the selector hit, authorization branch and version write in an image."""
    pcs = list(boundaries(code))
    if pcs[-1] != len(code):
        raise ValueError("truncated PUSH")
    # PUSH data can itself contain JUMPI, SSTORE, or any other opcode.
    ops = {pc: code[pc] for pc in pcs[:-1]}
    hits = [code[p + 7] for p, op in ops.items() if op == 0x63 and
            code[p + 1:p + 7] == bytes.fromhex("d55ec6971460") and ops.get(p + 8) == 0x57]
    if len(hits) != 1 or ops.get(hits[0]) != 0x5b:
        raise ValueError("expected one upgrade selector and a JUMPDEST")
    start = hits[0]
    jumps = [pc for pc, op in ops.items() if pc > start and op == 0x57]
    writes = [pc for pc, op in ops.items() if pc > start and op == 0x55]
    if len(jumps) != 1 or len(writes) != 1 or jumps[0] >= writes[0] or ops.get(writes[0]+1) != 0:
        raise ValueError("expected an authorization branch followed by SSTORE and STOP")
    return start, jumps[0] + 1, writes[0]


def replay(code):
    start, write, stop = layout(code)
    blocks = [segment("adminGuard", start, write, "", code=code),
              segment("adminKey", write, stop, "", code=code)]
    # Keep the PUSH20 read symbolic. The Config.gatedAdmin lemma checks its
    # value for all administrators, independently of the sample image.
    paths = "\n".join(blocks).replace("[destinations]; decide", "[d.gatedJumps]; split <;> decide")
    # Specialize prechecked opcode rules instead of reducing the entire EVM
    # step relation on the symbolic image at each program counter.
    for pc in boundaries(code):
        if not start <= pc < stop:
            continue
        op = code[pc]
        if op in SHAPES:
            rule = f"IR.Region.op{op:02x} rfl"
        elif op == 0x73:
            rule = "Storage.step_next (IR.Checked.pushWide (n := 20) (by decide) rfl rfl)"
        elif op == 0x60:
            rule = "Storage.step_next (Steps.push1 rfl rfl)"
        elif op == 0x57:
            continue
        else:
            raise ValueError(f"unknown admin opcode at {pc}")
        paths = paths.replace("\n    rfl (by simp)", f"\n    ({rule}) (by simp)", 1)
    paths = re.sub(r"\bcode\b", "d.gatedRuntime", paths)
    return paths.replace("theorem ", "private theorem ").replace("(i : Input)", "(d : Config) (i : Input)")


def generated():
    variants = [replay(Config.runtime_for(0, 0, 0, wide, gated=True)) for wide in (False, True)]
    if variants[0] != variants[1]:
        raise ValueError("proxy modes have incompatible administrative blocks")
    return variants[0]


def updated(source):
    if source.count(BEGIN) != 1 or source.count(END) != 1:
        raise ValueError("expected a single generated section")
    before, rest = source.split(BEGIN)
    _, after = rest.split(END)
    return before + BEGIN + generated() + END + after


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="check the generated paths without writing")
    args = parser.parse_args()
    source = TARGET.read_text()
    result = updated(source)
    if args.check:
        if result != source:
            parser.error("stale proxy proof, run scripts/proxy_admin.py")
    elif result != source:
        TARGET.write_text(result)

#!/usr/bin/env python3
"""Limits and Token through the Core backend: Anvil against the IR interpreter."""
from pathlib import Path
import random
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from backend.core import chain, codegen, ir
from backend.core.evm import MAX


def words(rng, m, people):
    """Arguments biased toward boundaries, with occasional invalid encodings."""
    out = []
    for t, _ in m.words():
        if t == "address":
            out.append(rng.choice(people) if rng.random() < .96 else rng.choice([1 << 160, MAX]))
        else:
            out.append(rng.choice([0, 1, 5, 100, 1000, MAX, MAX-1, rng.randrange(2000)]))
    return out


def zero_updates(node):
    program = ir.parse("""
contract Vault
storage credit(address)
event Credited(indexed address, indexed address, uint256)
method creditTo(address to, uint256 value) returns (bool) {
  n = sload credit[to]
  sstore credit[to] (add n value)
  log Credited(caller, to, value)
  return 1
}
""")
    sender = 0xA11CE
    pair = chain.Pair(node, [sender])
    out = codegen.compile(program)
    out.program = program  # Compare against the unspecialized interpreter.
    a, _ = pair.deploy(sender, out)
    for amount in (0, 7, 0):
        data = chain.calldata(program.methods[0].signature, sender, amount)
        ok, _, _ = pair.call(sender, a, data)
        assert ok
        tx = {"from": chain.address(sender), "to": chain.address(a), "data": "0x"+data.hex()}
        trace = node.rpc("debug_traceCall", tx, "latest", {"disableMemory": True, "disableStorage": True})
        effects = [s["op"] for s in trace["structLogs"] if s["op"] in ("SLOAD", "SSTORE", "LOG3")]
        assert effects == (["SLOAD", "SSTORE", "LOG3"] if amount else ["LOG3"]), effects


def run(node, name, args, calls, seed):
    rng = random.Random(seed)
    out = codegen.compile(ir.load(ROOT / f"tests/core/{name}.ir"))
    people = [0xa11ce000+i for i in range(3)] + [0]
    pair = chain.Pair(node, people[:3])
    a, r = pair.deploy(people[0], out, args)
    good = 0
    for _ in range(calls):
        m = rng.choice(out.program.methods)
        data = chain.calldata(m.signature, *words(rng, m, people))
        kind = rng.random()
        if kind < .04:
            data = data[:rng.randrange(len(data))]
        elif kind < .08:
            data += b"\x01"
        ok, _, _ = pair.call(rng.choice(people[:3]), a, data, rng.choice([0]*30+[1]))
        good += ok
    print(f"{name}: runtime {len(out.runtime)} B, creation {len(out.creation)} B, deploy "
          f"{int(r['gasUsed'], 16):,} gas, {good}/{calls} calls succeeded, all agree")


if __name__ == "__main__":
    with chain.anvil() as node:
        zero_updates(node)
        run(node, "Limits", [], 300, 1)
        run(node, "Token", [1000], 500, 2)
        run(node, "Token", [MAX], 200, 3)

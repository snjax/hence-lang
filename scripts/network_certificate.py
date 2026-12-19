"""Propose a topological order and storage frames for a pinned runtime set.

The Python scan only generates hints. Lean checks control transfers and
actual storage destinations, then exports a statement about execution.
"""
import json
from graphlib import CycleError, TopologicalSorter


def _hints(code):
    pc = 0
    top = second = None
    targets = set()
    slots = set()
    while pc < len(code):
        op = code[pc]
        pc += 1
        if 0x5f <= op <= 0x7f:
            width = op - 0x5f
            arg = code[pc:pc+width].ljust(width, b"\0")
            pc += width
            top, second = int.from_bytes(arg, "big"), top
        elif op == 0x5a:
            top, second = None, top
        else:
            if op == 0x55 and top is not None:
                slots.add(top)
            if op in (0xf1, 0xfa) and second is not None:
                targets.add(second % (1 << 160))
            top = second = None
    return sorted(slots), sorted(targets)


def propose(peers):
    """Sort independently of JSON key order. Every callee follows its callers."""
    order = TopologicalSorter()
    slots = {}
    for a, code in sorted(peers.items()):
        slots[a], targets = _hints(code)
        order.add(a)
        for b in targets:
            if b in peers:
                order.add(b, a)
    try:
        return slots, list(order.static_order())
    except CycleError as exc:
        raise ValueError("closed network requires an acyclic peer graph") from exc


def _replace(files, path, needle, replacement):
    if files[path].count(needle) != 1:
        raise ValueError("cannot bind the network certificate to " + path)
    files[path] = files[path].replace(needle, replacement)


def attach(files, peers, writes, trust):
    slots, order = propose(peers)

    def addr(a):
        return f"⟨{a}, by decide⟩"

    rows = ", ".join(f"({addr(a)}, {s})" for a, s in slots.items())
    ranks = ", ".join(map(addr, order))
    check = "native_decide" if trust else "decide +kernel"
    _replace(files, "Expected.lean", "def Delivery : Prop :=", f"""
def peerWrites : World.Execution.NetworkFrame.Writes := [{rows}]
def Delivery : Prop :=
  World.Execution.NetworkFrame.Guarantee pinnedRuntime peers {writes} peerWrites ∧
  World.Execution.NetworkFrame.History pinnedRuntime peers {writes} peerWrites ∧""")
    files["Certificate.lean"] += f"""
namespace FormalEVM.FixedRequest
open World.Execution.NetworkFrame
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
theorem network : Guarantee code peers {writes} FormalEVM.Request.peerWrites :=
  sound (order := [{ranks}]) (by {check})
end FormalEVM.FixedRequest
"""
    # Place the new conjunct outside the existing existential witnesses.
    _replace(files, "Request.lean", "theorem delivered : Delivery :=",
             "theorem delivered : Delivery := by\n  refine ⟨FixedRequest.network, FixedRequest.network.history, ?_⟩\n  exact")
    report = json.loads(files["assumptions.json"])
    report["network"] = {
        "peerWritableSlots": slots, "order": order,
        "entry": "non-precompile client at its own address, distinct from all installed peers",
        "guarantees": ["independent peer entry", "no external frame", "no active owner reentered",
                       "suspended storage frozen", "joint prefix frame", "joint invocation history",
                       "failed frame rolls back the entire journal"],
    }
    files["assumptions.json"] = json.dumps(report, indent=2, sort_keys=True)+"\n"

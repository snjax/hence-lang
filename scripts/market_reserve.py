"""Relocate the four shared lock-to-query blocks from a linked Market image."""
from collections import Counter

MODULE = "FormalEVM.IR.Auto.ServiceReserve"

# Keys come from the direct-trade plans. The receive path uses ethInput too.
PATHS = {
    "ethInput": ("ethToToken", "input", "acquireEI"),
    "ethOutput": ("ethToToken", "output", "acquireEO"),
    "tokenInput": ("tokenToEth", "input", "acquireTI"),
    "tokenOutput": ("tokenToEth", "output", "acquireTO"),
}


def claim(labels):
    return f"IR.Auto.ServiceReserve.Certificate code {labels['query']} (IR.GatedBucket.rejectPC plan) locks"


def generate(plan, code, labels):
    """Read the saved PC from PUSH2 itself. Lean also checks its width,
    alignment, valid jump destination, lock bytes and actual query target.
    """
    expected = {(key, transfer): 1 for key in PATHS for transfer in (False, True)}
    if Counter((r["path"], r["recipient"] is not None) for r in plan["direct"]) != expected:
        raise ValueError("expected a swap and a transfer for each direct reserve path")
    sites = []
    for direction, exact, label in PATHS.values():
        pc = labels[label]
        if not 0 <= pc <= len(code) - 7:
            raise ValueError("reserve call falls outside runtime")
        ret = int.from_bytes(code[pc + 5:pc + 7], "big")
        sites.append(f"  | .{direction}, .{exact} => ⟨{pc}, {ret}⟩")
    return f"""def locks : IR.Auto.ServiceReserve.Sites
{chr(10).join(sites)}

theorem reserves : {claim(labels)} :=
  IR.Auto.ServiceReserve.certify prices (by native_decide)
"""

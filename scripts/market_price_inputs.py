"""Recover price continuations from the actual reserve and price calls."""
import market_reserve

MODULE = "FormalEVM.IR.Auto.ServicePriceInputs"


def sites(code, labels):
    out = {}
    for direction, exact, label in market_reserve.PATHS.values():
        acquire = labels[label]
        if not 0 <= acquire <= len(code) - 7:
            raise ValueError("reserve call falls outside runtime")
        pc = int.from_bytes(code[acquire + 5:acquire + 7], "big")
        if pc + 4 > len(code):
            raise ValueError("price continuation falls outside runtime")
        entry = labels[{"input": "priceInput", "output": "priceOutput"}[exact]]
        resume = int.from_bytes(code[pc + 2:pc + 4], "big")
        out[direction, exact] = entry, resume
    return out


def claim(labels):
    return (f"IR.Auto.ServicePriceInputs.Certificate code {labels['query']} "
            f"(IR.GatedBucket.rejectPC plan) {labels['priceExit']} locks priceSites")


def generate(plan, code, labels):
    """Emit after market_reserve.generate, which checks the direct plan.
    Lean checks the actual PC, prelude, ordering, kernel and return jump.
    """
    rows = [f"  | .{direction}, .{exact} => ⟨{entry}, {resume}⟩"
            for (direction, exact), (entry, resume) in sites(code, labels).items()]
    return f"""def priceSites : IR.Auto.ServicePriceInputs.Sites
{chr(10).join(rows)}

theorem priceInputs : {claim(labels)} :=
  IR.Auto.ServicePriceInputs.certify reserves (by native_decide)
"""

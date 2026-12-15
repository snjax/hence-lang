"""Replay the post-price guard and stack preparation in the linked image."""
import segments

MODULE = "FormalEVM.IR.Auto.ServicePriceLimits"


def claim(labels):
    return (f"IR.Auto.ServicePriceLimits.Certificate code {labels['query']} "
            f"(IR.GatedBucket.rejectPC plan) {labels['priceExit']} locks priceSites "
            f"⟨{labels['payToken']}, {labels['payEth']}, {labels['refundExcess']}⟩")


def fragments(code, labels):
    # A continuation is split by actual control transfers, never by byte
    # counts. Only the ETH input path carries its limit below the result.
    specs = [(label + str(n), label, {"run": n},
              "x l t" if label == "eiPrice" and n == 0 else "x t", ["*"])
             for label, count in (("eiPrice", 2), ("eoPrice", 3), ("noRefund", 1),
                                  ("tiPrice", 2), ("toPrice", 2))
             for n in range(count)]
    return segments.resolve(code, labels, specs)


def branch(label):
    args = "x l t" if label == "eiPrice" else "x t"
    proof = f"""    · have guard := {label}0 i e s {args} m
      split at guard
      next denied =>
        rw [ite_eq_left denied]
        exact guard
      next passed =>
        rw [ite_eq_right passed]
        have tail := {label}1 i e s x t m"""
    if label != "eoPrice":
        return proof + """
        exact Storage.join guard tail"""
    return proof + """
        split at tail
        next equal =>
          rw [ite_eq_left equal]
          exact Storage.join (Storage.join guard tail) (noRefund0 i e s x t m)
        next excess =>
          rw [ite_eq_right excess]
          have refund := eoPrice2 i e s x t m
          rw [subExact fit (Nat.le_of_not_lt passed)] at refund
          exact Storage.join (Storage.join guard tail) refund"""


def generate(plan, code, labels):
    """After market_price_inputs.generate. Its saved PC must actually be the
    first instruction of the selected limit check, even for shifted images.
    """
    parts = ["section\nopen IR.Auto.ServicePriceLimits"]
    parts.extend(segments.segment(*row, code=code, native_region=True) for row in fragments(code, labels))
    proof = "\n".join(map(branch, ("eiPrice", "eoPrice", "tiPrice", "toPrice")))
    # Compare symbolic words at the join. A different comparison in a
    # candidate must fail without evaluating 32 unknown calldata bytes.
    parts.append(f"""attribute [local irreducible] EVM.read
theorem priceLimits : {claim(labels)} where
  inputs := priceInputs
  payouts := by rw [destinations]; decide
  call := by native_decide
  path := by
    intro dir k i e s x l t m fit
    -- Reduce just the two definitions. Simplifying through the full
    -- storage predicate also expands the symbolic fee and frame.
    cases dir <;> cases k <;> unfold landing choose
{proof}
end
""")
    return "\n".join(parts)

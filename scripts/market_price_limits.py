"""Replay the post-price guard and stack preparation in the linked image."""
import segments
from market_reserve import PATHS

MODULE = "FormalEVM.IR.Auto.ServicePriceLimits"


def claim(labels):
    return (f"IR.Auto.ServicePriceLimits.Certificate code {labels['query']} "
            f"(IR.GatedBucket.rejectPC plan) {labels['priceExit']} locks priceSites "
            f"⟨{labels['payToken']}, {labels['payEth']}, {labels['refundExcess']}, directRules⟩")


def fragments(code, labels):
    # A continuation is split by actual control transfers, never by byte
    # counts. Only the ETH input path carries its limit below the result.
    specs = [(label + str(n), label, {"run": n},
              "x l t" if label == "eiPrice" and n == 0 else "x t", ["*"])
             for label, count in (("eiPrice", 2), ("eoPrice", 3), ("noRefund", 1),
                                  ("tiPrice", 2), ("toPrice", 2))
             for n in range(count)]
    return segments.resolve(code, labels, specs)


def rule(plan, entries, path, code, start, end):
    """The source selects the strict cases. Recover the selector immediate
    from the linked bytes and prove its value before using it symbolically.
    """
    import market
    named, tag, empty = market.price_rule(plan, entries, path)
    if not (named or tag is not None or empty):
        return "false", 0, None
    extra = 8 if path == "ethOutput" else 12  # price == limit
    literal = None
    if tag is not None:
        pred = f"{tag} = tag"
        extra += (16 if tag == 0 else 17) + 6  # selector, AND, OR
        if tag >= 65536:
            at, = [p for p in segments.boundaries(code) if start <= p < end and 0x62 <= code[p] <= 0x63]
            literal = f"read {code[at] - 0x5f} (code.drop {at + 1}) = {tag}"
        if empty is not None:
            pred = f"empty = true ∨ {pred}" if empty else f"¬ empty = true ∧ {pred}"
            extra += 8 if empty else 11
    elif empty is not None and empty != named:
        pred = "empty = true" if empty else "¬ empty = true"
        extra += (5 if empty else 8) + 6
    else:
        return "true", extra + 3, None
    return f"decide ({pred})", extra, literal


def branch(label, extra, literal):
    args = "x l t" if label == "eiPrice" else "x t"
    normalize = ""
    if extra:
        if literal:
            normalize += f"\n      have tagValue : {literal} := by native_decide"
        refs = "tagValue, " if literal else ""
        normalize += f"""
      simp only [{refs}List.drop_zero, EVM.selector, flagAnd, flagOr, flagZero, ite_not] at guard"""
    proof = f"""    · have guard := {label}0 i e s {args} m{normalize}
      split at guard
      next denied =>
        rw [ite_eq_left denied]
        exact guard
      next passed =>
        rw [ite_eq_right passed]
        have tail := {label}1 i e s x t m"""
    if label != "eoPrice":
        return proof + """
        have combined := Storage.join guard tail
        exact combined"""
    return proof + """
        split at tail
        next equal =>
          rw [ite_eq_left equal]
          have combined := Storage.join (Storage.join guard tail) (noRefund0 i e s x t m)
          exact combined
        next excess =>
          rw [ite_eq_right excess]
          have refund := eoPrice2 i e s x t m
          rw [subExact fit (by omega : x ≤ i.value)] at refund
          have combined := Storage.join (Storage.join guard tail) refund
          exact combined"""


def generate(plan, code, labels):
    """After market_price_inputs.generate. Its saved PC must actually be the
    first instruction of the selected limit check, even for shifted images.
    """
    import market
    parts = ["section\nopen IR.Auto.ServicePriceLimits\nset_option linter.unusedSimpArgs false"]
    entries = market.entries(plan)
    spans = {name: (start, end) for name, start, end, *_ in fragments(code, labels)}
    rules = ["def directRules : DSL.Exchange.Direction → DSL.Exchange.Exact → Rule"]
    branches = []
    for label, (path, (direction, exact, _)) in zip(("eiPrice", "eoPrice", "tiPrice", "toPrice"), PATHS.items(), strict=True):
        pred, extra, literal = rule(plan, entries, path, code, *spans[label + "0"])
        args = " ".join(arg if arg in pred else "_" for arg in ("tag", "empty"))
        rules.append(f"  | .{direction}, .{exact} => ⟨fun {args} => {pred}, {extra}⟩")
        branches.append(branch(label, extra, literal))
    parts.append("\n".join(rules))
    parts.extend(segments.segment(*row, code=code, native_region=True) for row in fragments(code, labels))
    proof = "\n".join(branches)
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
    cases dir <;> cases k <;> unfold landing choose <;>
      simp only [Targets.strict, directRules, IR.Region.sig, decide_eq_true_eq, beq_iff_eq,
        Bool.false_eq_true, false_and, false_or, true_and]
{proof}
end
""")
    return "\n".join(parts)

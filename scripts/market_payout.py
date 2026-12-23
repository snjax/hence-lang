"""Replay the token and refund continuations of a linked price certificate."""
import segments

MODULE = "Hence.IR.Auto.ServicePayout"


def claim(labels):
    return (f"IR.Auto.ServicePayout.Certificate code {labels['query']} "
            f"(IR.GatedBucket.rejectPC plan) {labels['priceExit']} locks priceSites "
            f"⟨{labels['payToken']}, {labels['payEth']}, {labels['refundExcess']}, directRules⟩ "
            f"{labels['perform']} {labels['transferGas']} {labels['tokenPaid']}")


def fragments(code, labels):
    """Cut the linked ABI encoder at its actual MSTOREs. Keep memory opaque
    between stores so that the 64-byte reserve query buffer can be arbitrary.
    """
    start, stop = labels["payout"], labels["collect"]
    stores = [p for p in segments.boundaries(code) if start <= p < stop and code[p] == 0x52]
    if len(stores) != 3:
        raise ValueError("expected the transfer selector, amount and recipient stores")
    a, b, c = stores
    rest = f"{labels['tokenPaid']} x y z t"
    return [
        ("payoutJump", labels["payToken"], labels["tokenPaid"], "x y z t"),
        ("payoutHeader", start, a, "x t " + rest),
        ("payoutAmount", a + 1, b, "x t " + rest),
        ("payoutRecipient", b + 1, c, "t " + rest),
        ("payoutCall", c + 1, stop, rest),
    ]


def generate(plan, code, labels):
    """Append after market_price_limits.generate, reusing the no-refund
    continuation for the successful ETH refund. Issuing CALL itself and
    decoding its result use shared byte checks for each new runtime.
    """
    rows = fragments(code, labels)
    parts = ["section\nopen IR.Auto.ServicePayout Market.Token.Memory World.Execution"]
    parts.extend(segments.segment(*row, ["*"], code=code, native_region=True) for row in rows)
    a, b, c = (start for _, start, _, _ in rows[2:])
    rest = f"{labels['tokenPaid']},x,y,z,receiver.val"
    parts.append(f"""theorem payout : {claim(labels)} where
  limits := priceLimits
  shared := IR.Auto.ServicePayout.shared (by native_decide)
    (priceLimits.inputs.reader.site .ethToToken .input).gate
  valid := by rw [destinations]; decide
  refund := IR.Auto.ServicePayout.send (by native_decide)
    (priceLimits.inputs.reader.site .ethToToken .input).gate
  resume := noRefund0
  path := by
    intro i e s x y z receiver m len
    refine Storage.join (k := 49) (payoutJump i e s x y z receiver.val m) ?_
    refine Storage.join (k := 37) (payoutHeader i e s x receiver.val y z m) ?_
    refine Storage.first (g := 3) (t := s)
      (b := ⟨{a},[x,receiver.val,{rest}],header payoutId m⟩)
      (Storage.mstore (n := 64) rfl len (by decide) (header_ok payoutId (by rfl))) (by simp) ?_
    refine Storage.join (k := 31) (payoutAmount i e s x receiver.val y z _) ?_
    refine Storage.first (g := 6) (t := s)
      (b := ⟨{b},[receiver.val,{rest}],staged m payoutId 32 x⟩)
      (Storage.mstore (n := 64) rfl (header_length _ len) (by decide)
        (Market.Token.Memory.amount (n := 32) len (by decide) payoutId x)) (by simp) ?_
    refine Storage.join (k := 22) (payoutRecipient i e s receiver.val x y z _) ?_
    refine Storage.first (g := 3) (t := s)
      (b := ⟨{c},[{rest}],(Transfer.Request.transfer receiver x).bytes⟩)
      (Storage.mstore (n := 68) rfl (staged_length ..) (by decide)
        (finishPayout m receiver.val x)) (by simp) ?_
    exact payoutCall i e s x y z receiver.val _
end
""")
    return "\n".join(parts)

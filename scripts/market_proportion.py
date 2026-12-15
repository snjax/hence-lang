"""Replay the actual post-reserve blocks into the common LP math routine."""
from market_trades import block

MODULE = "FormalEVM.IR.Auto.ServiceProportion"


def site(labels, add):
    return (f"⟨{labels['acquireAdd' if add else 'acquireRemove']}, "
            f"{labels['addReserved' if add else 'removeReserved']}⟩")


def claim(labels):
    return (f"IR.Auto.ServiceProportion.Certificate code {labels['query']} "
            f"(IR.GatedBucket.rejectPC plan) {site(labels, True)} {site(labels, False)} "
            f"{labels['addPriced']} {labels['removePriced']}")


def generate(plan, code, labels, ops, entry_steps):
    # Infer every opcode and literal from the image. Lean checks the
    # resulting stack against the independent argument order in Certificate.
    kernel = labels["proportion"]
    parts = ["section\nopen World.Execution IR.Auto.ServiceProportion"]
    for add in (True, False):
        key = "add" if add else "remove"
        pc, resume = labels[key + "Reserved"], labels[key + "Priced"]
        instructions = block(code, pc, ops, resume)
        fee, span, steps = entry_steps(
            pc, instructions,
            arguments=() if add else (4,),
            load="(off := 0) room (x := read 32 m) (by simp)",
            fallthrough="simp only [Proof.flag_zero,Nat.not_lt,ite_eq_left paid]" if add else None)
        if add:
            stack = f"read 32 m,shares,d.input.value,d.balance-d.input.value,1,{resume},shares"
            finish = "rw [Market.Liquidity.Replay.subExact bound paid]\n  "
        else:
            stack = f"d.balance,read 32 m,read 32 (d.input.data.drop 4),shares,0,{resume},shares"
            finish = ""
        parts.append(f"""theorem {key}PriceBytes : {span} := by native_decide
theorem {key}Inputs (d : Snapshot) (m : Bytes) (shares : Nat) (room : 32 ≤ m.length)
    {"(bound : d.balance < modulus) (paid : d.input.value ≤ d.balance)" if add else ""} :
    ReadPath code d ⟨{pc},[shares],m⟩ {fee} ⟨{kernel},[{stack}],m⟩ := by
  have facts := {key}PriceBytes
{steps}
  {finish}exact ReadPath.refl _
""")
    parts.append(f"""theorem pairKernel :
    Exchange.Proportion.check code {kernel} (IR.GatedBucket.rejectPC plan) = true := by native_decide
theorem lpPrice : {claim(labels)} where
  addQuery := IR.Auto.ServiceReserve.checked (by native_decide)
    (IR.GatedBucket.installed prices.decoded.admission.router.checked) prices.query
  removeQuery := IR.Auto.ServiceReserve.checked (by native_decide)
    (IR.GatedBucket.installed prices.decoded.admission.router.checked) prices.query
  add := by
    intro d m shares room bound width paid
    exact execute (addInputs d m shares room bound paid) pairKernel
      (by rw [destinations]; decide) (EVM.read_lt 32 _) width (by omega) (by omega) (by decide)
  remove := by
    intro d m shares room bound width
    exact execute (removeInputs d m shares room) pairKernel
      (by rw [destinations]; decide) bound (EVM.read_lt 32 _) (EVM.read_lt 32 _) width (by decide)
end
""")
    return "\n".join(parts)

"""Lift first issuance from the lock through the registry to the token collector."""
import segments

MODULE = "FormalEVM.IR.Auto.ServiceSeed"


def site(labels):
    fields = ("acquireFirst", "find", "factoryGas", "registry", "collect", "issued")
    return "⟨" + ",".join(str(labels[f]) for f in fields) + "⟩"


def claim(labels):
    return f"IR.Auto.ServiceSeed.Certificate code (IR.GatedBucket.rejectPC plan) {site(labels)}"


def generate(plan, code, labels):
    """Split only at real opcode boundaries. Lean checks every stack and jump."""
    pcs = tuple(segments.boundaries(code))

    def locations(start, end, op):
        return [pc for pc in pcs if start <= pc < end and code[pc] == op]

    start, registry, more = labels["acquireFirst"] + 4, labels["registry"], labels["more"]
    mint, issued = labels["mint"], labels["issued"]
    load, = locations(start, registry, 0x54)
    first, second = locations(registry, more, 0x55)
    facts = [
        segments.segment(name, left, right, stack, mem, code=code, native_region=True)
        for name, left, right, stack, mem in [
            ("seedPush", start, load, "", []),
            ("seedJump", load + 1, registry, "asset ret", []),
            ("seedSupply", registry + 7, first, "cash", ["*"]),
            ("seedOwner", first + 1, second, "cash", ["*"]),
            ("seedAmount", second + 1, more, "cash", ["*"]),
            ("seedCollect", mint, issued, "tokens cash", ["*"]),
        ]
    ]
    facts.append(f"""theorem seedStart : IR.Auto.ServiceSeed.Start code {site(labels)} := by
  intro i e t
  have op : (code[{load}]?.getD 0).toNat = 0x54 := by native_decide
  exact Storage.join (Storage.join (seedPush i e t) (IR.Region.load op (by simp)))
    (seedJump i e (t.touch 0) (t.current 0) {registry})

theorem seedWrites : IR.Auto.ServiceSeed.Writes code {site(labels)} := by
  intro i e t cash m rw addr
  have op₁ : (code[{first}]?.getD 0).toNat = 0x55 := by native_decide
  have op₂ : (code[{second}]?.getD 0).toNat = 0x55 := by native_decide
  have mid := seedOwner i e (Market.Liquidity.issued t e cash) cash m
  rw [LP.unitKey addr] at mid
  let u := Market.Liquidity.fresh t e cash
  have tail := Storage.join (seedAmount i e u cash m)
    (seedCollect i e u (IR.Auto.ServiceSeed.amount i) cash m)
  exact ((((seedSupply i e t cash m).trans (IR.Region.store op₁ rw (by simp))).trans mid).trans
    (IR.Region.store op₂ rw (by simp))).trans tail

theorem seed : {claim(labels)} where
  acquire := IR.Auto.ServiceLiquidityEntry.acquire (by native_decide)
  lookup := ⟨_,_,factoryLookup⟩
  resume := by rw [destinations]; decide
  valid := by rw [destinations]; decide
  start := seedStart
  check := by native_decide
  writes := seedWrites
""")
    return "\n".join(facts)

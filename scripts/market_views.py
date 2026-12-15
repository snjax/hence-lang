"""Generate source-bound continuations for the inherited local Market getters."""
import segments

MODULE = "FormalEVM.Market.GetterReplay"

# The DSL base supplies these roles. Offsets, selector routes, narrowing
# instructions, storage keys and the concrete return path come from the image.
GETTERS = ("totalSupply", "balanceOf", "allowance", "factoryAddress", "tokenAddress",
           "name", "symbol", "decimals")
METADATA = {"name": "DSL.LP.nameWord", "symbol": "DSL.LP.symbolWord", "decimals": "18"}


def claim(labels):
    return ("Market.GetterReplay.Certificate raw code plan targets "
            f"{labels['receive']} gates readers")


def prefix(name, key, code, start, finish):
    proof = "  exact ⟨0,by decide,Storage.Path.refl _ _⟩"
    if start != finish:
        yield segments.segment(name + "Decode", start, finish, "", code=code, native_region=True)
        proof = f"""  have clean := (Exchange.wellTyped .{name} i).mp ok.2.2
  simp only [Exchange.dirty,Token.arg] at clean
  have path := {name}Decode i e st
  rw [ite_eq_left clean] at path
  exact ⟨_,by decide,path⟩"""
    yield f"""theorem {name}Prefix : GetterReplay.Prefix .{name} {key} code := by
  intro i e st ok
{proof}"""


def _getter(name, key, code, start, finish):
    yield from prefix(name, key, code, start, finish)
    indexed = name in ("balanceOf", "allowance")
    pair = name == "allowance"
    # Split only at the storage access. The produced Plain theorems force the
    # actual slot computation and the destination of the jump to match.
    sites = (i for i in segments.boundaries(code) if finish <= i < len(code))
    load = next(i for i in sites if code[i] == 0x54)
    jump = next(i for i in sites if code[i] == 0x56)
    yield segments.segment(name + "Slot", finish, load, "a" if indexed else "", code=code, native_region=True)
    yield segments.segment(name + "Send", load+1, jump+1, "v", ["a", "b"] if pair else [], code=code, native_region=True)
    yield f"theorem {name}Read : (code[{load}]?.getD 0).toNat = 0x54 := by native_decide"

    args = (" (Token.arg i 4)" if indexed else "") + (" (Token.arg i 36)" if pair else "")
    proof = [f"theorem {name}Body : GetterReplay.Body .{name} {key} code := by",
             "  intro i e st live s origin cap ok who scope rep valid before",
             f"  have slot := {name}Slot i e st" + (" (Token.arg i 4)" if indexed else "")]
    if indexed:
        bits = ",Nat.shiftRight_or_distrib,Nat.or_eq_zero_iff" if pair else ""
        proof.extend([f"  have clean := (Exchange.wellTyped .{name} i).mp ok.2.2",
                      f"  simp only [Exchange.dirty{bits},narrow] at clean"])
        if not pair:
            proof.append("  rw [LP.unitKey clean] at slot")

    proof.extend([f"  have loaded := (before.fixed slot).load {name}Read (by simp)",
                  f"  have path := loaded.fixed ({name}Send i e _ _" + (args if pair else "") + ")"])
    relation = {"balanceOf": "rep.lp.funds _ clean", "allowance": "rep.lp.limits _ _ scope",
                "totalSupply": "rep.lp.total", "factoryAddress": "rep.factory"}.get(name, "rep.token")
    if name in METADATA:
        word = METADATA[name]
        proof.append(f"  erw [{relation},GetterReplay.mask {word} _ (by decide)] at path")
    else:
        proof.append(f"  erw [{relation}] at path")

    if name in ("tokenAddress", "factoryAddress"):
        value = "DSL.Exchange." + name.removesuffix("Address") + " s"
        spec = f"DSL.Exchange.{name}_iff valid who"
    else:
        view = f"(.{name}{args})"
        value = f"DSL.Exchange.visible s {view}"
        spec = f"DSL.Exchange.view_iff (v := {view}) valid who " \
               "(by simp [DSL.LP.View.Valid,DSL.LP.View.args" + (",clean" if indexed else "") + "])"
    mem = "(len := 64) (fee := 3) (tail := write 32 (Token.arg i 36))" if pair else \
          "(len := 0) (fee := 6) (tail := [])"
    shape = "rfl" if pair else "(by simp <;> rfl)"
    proof.extend([f"  refine ⟨{value}, fun _ _ => {spec}, ?_⟩",
                  "  have response := path.fixed (getterReply i e _ _ _)",
                  f"  exact response.reply {mem}",
                  f"    getterReturn (by simp) (by decide) {shape} (by omega)"])
    yield "\n".join(proof)


def views(plan, code, labels):
    """Insert after market_replay.decoding, with MODULE imported in the prelude."""
    from market_replay import decoder_blocks
    reply = labels["reply"]
    proofs = ["section", "open Market IR.Auto.ServiceReplay",
              segments.segment("getterReply", reply, reply+1, "v", ["*"], code=code, native_region=True),
              f"theorem getterReturn : IR.wordReturn code {reply+1} = true := by native_decide"]
    rows = {r["name"]: (i, r) for i, r in enumerate(plan["surface"]["abi"])}
    paths = []
    for name in GETTERS:
        index, row = rows[name]
        key = f"decode{index}"
        start = labels[name + ".body"]
        _, blocks = decoder_blocks(row, labels["reject"], code[start])
        finish = start + sum(2 if type(op) is int else 1 for block in blocks for op in block)
        proofs.extend(_getter(name, key, code, start, finish))
        paths.append(f"    · exact ⟨{key}, by simp [readers], by native_decide, {name}Prefix, {name}Body⟩")
    proofs.append(f"""theorem views : {claim(labels)} where
  decoding := decoding
  parsed := by native_decide
  paths := by
    intro m member
    simp only [GetterReplay.methods,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with {" | ".join(["rfl"] * len(paths))}
{chr(10).join(paths)}
end""")
    return "\n".join(proofs)

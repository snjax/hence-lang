import FormalEVM.Exchange.State

namespace FormalEVM.Exchange
open EVM IR
open Token (arg)
set_option maxRecDepth 24000
set_option maxHeartbeats 1400000

variable {live : LP.Scope} {i : Input} {e : Storage.Env} {st : Storage.State} {s : DSL.State}

theorem assetFits (ok : Decodes .setup i) : arg i 4 < 2^160 := by
  have h : arg i 4 >>> 160 = 0 := (wellTyped .setup i).mp ok.2.2
  rwa [Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff_lt (by decide)] at h

private theorem install (ok : Decodes .setup i) (who : e.caller < 2^160)
    (v : DSL.Exchange.Valid s) (rep : Represents live st s) :
    Realizes live e i .setup st s (DSL.Exchange.setupResult s e.caller (arg i 4) e.static) := by
  have p := decode ok e st
  change Reached code i e st 512 ⟨680,[arg i 4],[]⟩ st at p
  have first := (p.fixed (Paths.getAsset i e st _)).load (by decide +kernel) (by simp)
  have second := (first.fixed (Paths.getCreator i e _ _ _)).load (by decide +kernel) (by simp)
  have ready := second.fixed (Paths.fresh i e _ _ _ _)
  change Reached code i e st _
    ⟨if flag (arg i 4 = 0) ||| (st.current factorySlot ||| st.current 0) = 0 then 695 else 48,
      [arg i 4],[]⟩ ((st.touch 0).touch factorySlot) at ready
  have test : flag (arg i 4 = 0) ||| (st.current factorySlot ||| st.current 0) = 0 ↔
      DSL.Exchange.factory s = 0 ∧ DSL.Exchange.token s = 0 ∧ arg i 4 ≠ 0 := by
    simp only [Nat.or_eq_zero_iff,rep.factory,rep.token,flag]
    split <;> grind
  simp only [test] at ready
  generalize ha : arg i 4 = a at ready ⊢
  unfold DSL.Exchange.setupResult
  split
  next fresh =>
    rw [ite_eq_left fresh] at ready
    have write := ready.fixed (Paths.assetUpdate i e _ _)
    split
    next ro => exact .staticViolation ro (write.staticWrite (by decide +kernel) ro)
    next rw =>
      have asset : a < 2^160 := ha ▸ assetFits ok
      have p := write.store (by decide +kernel) (by simpa using rw) (by simp)
      have q := (p.fixed (Paths.creatorUpdate i e _)).store (by decide +kernel)
        (by simpa using rw) (by simp)
      refine .success (by decide) (v.installed who asset fresh.2.2) ?_ ?_ .none ?_
      · exact fun h => ⟨h.address,h.balance,h.timestamp,h.payment⟩
      · subst a
        exact rep.install e _
      · subst a
        exact q.halt (rev := false) (data := []) (by rfl) (by decide)
  next bad =>
    rw [ite_eq_right bad] at ready
    exact .failure (ready.abort router.reject (by simp) (by decide))

theorem setup (ok : Decodes .setup i) (who : e.caller < 2^160)
    (v : DSL.Exchange.Valid s) (rep : Represents live st s) :
    Verified live e i .setup st s :=
  ⟨_,_,fun _ _ => DSL.Exchange.setup_iff v who (assetFits ok),install ok who v rep⟩

end FormalEVM.Exchange

import FormalEVM.Market.Decode
import FormalEVM.Exchange.State

namespace FormalEVM.Market
open Exchange
open EVM IR
set_option maxHeartbeats 1200000
set_option maxRecDepth 64000

variable {live : LP.Scope} {s : DSL.State} {st : Storage.State} {e : Storage.Env} {i : Input}

private theorem readOnly {m : Method} {x : Nat} {cap : Nat} (v : DSL.Exchange.Valid s)
    (rep : Represents live st s)
    (spec : ∀ o u, admits s e i m o u ↔ o = ⟨.success x,[]⟩ ∧ u = s)
    (small : x < modulus) (word : (method m).output ≠ .unit)
    (touch : ∃ k, commit st e i m = st.touch k)
    (path : ReachedFrom origin code i e st cap ⟨fragment.reply,[x],[]⟩ (commit st e i m))
    (room : cap ≤ 3000) : VerifiedFrom origin code live e i m st s := by
  refine ⟨⟨.success x,[]⟩,s,fun o u => (spec o u).trans (Prod.mk.injEq ..).symm.to_iff,
    .success small v id ?_ ?_ ?_⟩
  · obtain ⟨_,eq⟩ := touch
    rw [eq]
    exact rep.same rfl
  · obtain ⟨_,eq⟩ := touch
    rw [eq]
    exact .none
  · rw [output,ite_eq_right word]
    exact LP.reply fragment.toShared path (.inl rfl) room

theorem factoryAddress (ok : Decodes .factoryAddress i) (who : e.caller < 2^160)
    (v : DSL.Exchange.Valid s) (rep : Represents live st s) :
    VerifiedFrom origin code live e i .factoryAddress st s := by
  have q := ((decode ok e st).fixed (Paths.getFactory i e _)).load (by decide +kernel) (by simp)
  have path := q.fixed (Paths.sendFactory i e _ _)
  change ReachedFrom origin code i e st _ ⟨571,[st.current factorySlot],[]⟩ _ at path
  rw [rep.factory] at path
  exact readOnly v rep (fun _ _ => DSL.Exchange.factoryAddress_iff v who)
    (Nat.lt_trans v.metadata.factory (by decide)) (by decide +kernel)
    ⟨factorySlot,rfl⟩ path (by decide)

theorem tokenAddress (ok : Decodes .tokenAddress i) (who : e.caller < 2^160)
    (v : DSL.Exchange.Valid s) (rep : Represents live st s) :
    VerifiedFrom origin code live e i .tokenAddress st s := by
  have q := ((decode ok e st).fixed (Paths.getToken i e _)).load (by decide +kernel) (by simp)
  have path := q.fixed (Paths.sendToken i e _ _)
  rw [rep.token] at path
  exact readOnly v rep (fun _ _ => DSL.Exchange.tokenAddress_iff v who)
    (Nat.lt_trans v.metadata.token (by decide)) (by decide +kernel) ⟨0,rfl⟩ path (by decide)

private theorem mask (x t : Nat) (fits : x < modulus) :
    x * flag (flag (t = 0) = 0) % modulus = if t = 0 then 0 else x := by
  by_cases z : t = 0 <;> simp [flag,z,Nat.mod_eq_of_lt fits]


theorem name (ok : Decodes .name i) (who : e.caller < 2^160)
    (v : DSL.Exchange.Valid s) (rep : Represents live st s) :
    VerifiedFrom origin code live e i .name st s := by
  have q := ((decode ok e st).fixed (Paths.getName i e _)).load (by decide +kernel) (by simp)
  have path := q.fixed (Paths.sendName i e _ _)
  have data : (if 176 < 256 then ((read 10 (code.drop 1018)) <<< 176) % modulus else 0) = DSL.LP.nameWord := by decide +kernel
  rw [data] at path
  rw [rep.token,mask _ _ (by decide +kernel)] at path
  exact readOnly (x := DSL.Exchange.visible s .name) v rep
    (fun _ _ => DSL.Exchange.view_iff (v := .name) v who (by simp [DSL.LP.View.Valid,DSL.LP.View.args]))
    (by simp only [DSL.Exchange.visible,DSL.LP.View.value]; split <;> decide)
    (by decide +kernel) ⟨0,rfl⟩ path (by decide)

theorem symbol (ok : Decodes .symbol i) (who : e.caller < 2^160)
    (v : DSL.Exchange.Valid s) (rep : Represents live st s) :
    VerifiedFrom origin code live e i .symbol st s := by
  have q := ((decode ok e st).fixed (Paths.getSymbol i e _)).load (by decide +kernel) (by simp)
  have path := q.fixed (Paths.sendSymbol i e _ _)
  have data : (if 208 < 256 then ((read 6 (code.drop 1047)) <<< 208) % modulus else 0) = DSL.LP.symbolWord := by decide +kernel
  rw [data] at path
  rw [rep.token,mask _ _ (by decide +kernel)] at path
  exact readOnly (x := DSL.Exchange.visible s .symbol) v rep
    (fun _ _ => DSL.Exchange.view_iff (v := .symbol) v who (by simp [DSL.LP.View.Valid,DSL.LP.View.args]))
    (by simp only [DSL.Exchange.visible,DSL.LP.View.value]; split <;> decide)
    (by decide +kernel) ⟨0,rfl⟩ path (by decide)

theorem decimals (ok : Decodes .decimals i) (who : e.caller < 2^160)
    (v : DSL.Exchange.Valid s) (rep : Represents live st s) :
    VerifiedFrom origin code live e i .decimals st s := by
  have q := ((decode ok e st).fixed (Paths.getDecimals i e _)).load (by decide +kernel) (by simp)
  have path := q.fixed (Paths.sendDecimals i e _ _)
  rw [rep.token,mask _ _ (by decide +kernel)] at path
  exact readOnly (x := DSL.Exchange.visible s .decimals) v rep
    (fun _ _ => DSL.Exchange.view_iff (v := .decimals) v who (by simp [DSL.LP.View.Valid,DSL.LP.View.args]))
    (by simp only [DSL.Exchange.visible,DSL.LP.View.value]; split <;> decide)
    (by decide +kernel) ⟨0,rfl⟩ path (by decide)

end FormalEVM.Market

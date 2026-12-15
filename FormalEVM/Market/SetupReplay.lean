import FormalEVM.Market.UpdateReplay
import FormalEVM.Exchange.Setup

namespace FormalEVM.Market.UpdateReplay
open Exchange
open EVM IR
open Token (arg)
set_option maxRecDepth 64000
set_option maxHeartbeats 1400000

variable {live : LP.Scope} {i : Input} {e : Storage.Env} {st : Storage.State} {s : DSL.State}

/-- The linker supplies all PCs and all concrete steps. Both slots must be
    vacant and the token must be nonzero before either write can succeed. -/
structure Setup (code : Bytes) where
  first : Nat
  tokenRead : Nat
  vacant : Nat
  factoryRead : Nat
  freshPC : Nat
  assetWrite : Nat
  creatorWrite : Nat
  reject : Nat
  deny : Region.reject code reject = true
  tokenOp : (code[tokenRead]?.getD 0).toNat = 0x54
  factoryOp : (code[factoryRead]?.getD 0).toNat = 0x54
  assetOp : (code[assetWrite]?.getD 0).toNat = 0x55
  creatorOp : (code[creatorWrite]?.getD 0).toNat = 0x55
  halt : ∀ i e t, Storage.step code i e ⟨creatorWrite+1,[],[]⟩ t = .halt 0 false []
  getAsset : ∀ (i : Input) (e : Storage.Env) (s : Storage.State) (a : Nat),
    Storage.Plain code i e ⟨first,[a],[]⟩ s 2
      ⟨tokenRead,[0,a],[]⟩ s
  unused : ∀ (i : Input) (e : Storage.Env) (s : Storage.State) (t a : Nat),
    Storage.Plain code i e ⟨tokenRead+1,[t,a],[]⟩ s 22
      ⟨if (flag (a = 0) ||| t) = 0 then vacant else reject,[a],[]⟩ s
  getCreator : ∀ (i : Input) (e : Storage.Env) (s : Storage.State) (a : Nat),
    Storage.Plain code i e ⟨vacant,[a],[]⟩ s 9
      ⟨factoryRead,[factorySlot,a],[]⟩ s
  fresh : ∀ (i : Input) (e : Storage.Env) (s : Storage.State) (f a : Nat),
    Storage.Plain code i e ⟨factoryRead+1,[f,a],[]⟩ s 13
      ⟨if f = 0 then freshPC else reject,[a],[]⟩ s
  assetUpdate : ∀ (i : Input) (e : Storage.Env) (s : Storage.State) (a : Nat),
    Storage.Plain code i e ⟨freshPC,[a],[]⟩ s 2
      ⟨assetWrite,[0,a],[]⟩ s
  creatorUpdate : ∀ (i : Input) (e : Storage.Env) (s : Storage.State),
    Storage.Plain code i e ⟨assetWrite+1,[],[]⟩ s 11
      ⟨creatorWrite,[factorySlot,e.caller],[]⟩ s

theorem Setup.verify {origin : Frame} {code : Bytes} (r : Setup code)
    (ok : Decodes .setup i) (who : e.caller < 2^160) (v : DSL.Exchange.Valid s)
    (rep : Represents live st s) (p : ReachedFrom origin code i e st 512 ⟨r.first,[arg i 4],[]⟩ st) :
    VerifiedFrom origin code live e i .setup st s := by
  suffices RealizesFrom origin code live e i .setup st s
      (DSL.Exchange.setupResult s e.caller (arg i 4) e.static) from
    ⟨_,_,fun _ _ => DSL.Exchange.setup_iff v who (assetFits ok),this⟩
  have first := (p.fixed (r.getAsset i e st _)).load r.tokenOp (by simp)
  have unused := first.fixed (r.unused i e _ _ _)
  change ReachedFrom origin code i e st _
    ⟨if flag (arg i 4 = 0) ||| st.current 0 = 0 then r.vacant else r.reject,[arg i 4],[]⟩ _ at unused
  have test : flag (arg i 4 = 0) ||| st.current 0 = 0 ↔
      DSL.Exchange.token s = 0 ∧ arg i 4 ≠ 0 := by
    simp only [Nat.or_eq_zero_iff,rep.token,flag]
    split <;> grind
  simp only [test] at unused
  by_cases active : DSL.Exchange.token s = 0 ∧ arg i 4 ≠ 0
  case neg =>
    rw [ite_eq_right active] at unused
    rw [DSL.Exchange.setupResult,ite_eq_right (fun h => active h.2)]
    exact .failure (unused.abort r.deny (by simp) (by decide))
  rw [ite_eq_left active] at unused
  have second := (unused.fixed (r.getCreator i e _ _)).load r.factoryOp (by simp)
  have ready := second.fixed (r.fresh i e _ _ _)
  change ReachedFrom origin code i e st _
    ⟨if st.current factorySlot = 0 then r.freshPC else r.reject,[arg i 4],[]⟩ ((st.touch 0).touch factorySlot) at ready
  rw [rep.factory] at ready
  generalize ha : arg i 4 = a at ready ⊢
  unfold DSL.Exchange.setupResult
  split
  next fresh =>
    rw [ite_eq_left fresh.1] at ready
    have write := ready.fixed (r.assetUpdate i e _ _)
    split
    next ro => exact .staticViolation ro (write.staticWrite r.assetOp ro)
    next rw =>
      have asset : a < 2^160 := ha ▸ assetFits ok
      have p := write.store r.assetOp (by simpa using rw) (by simp)
      have q := (p.fixed (r.creatorUpdate i e _)).store r.creatorOp
        (by simpa using rw) (by simp)
      refine .success (by decide) (v.installed who asset fresh.2.2) ?_ ?_ .none ?_
      · exact fun h => ⟨h.address,h.balance,h.timestamp,h.payment⟩
      · subst a
        exact rep.install e _
      · subst a
        exact q.halt (rev := false) (data := []) (r.halt _ _ _) (by decide)
  next bad =>
    rw [ite_eq_right (fun h => bad ⟨h,by rwa [← ha]⟩)] at ready
    exact .failure (ready.abort r.deny (by simp) (by decide))

end FormalEVM.Market.UpdateReplay

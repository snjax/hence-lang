import FormalEVM.Liquidity.Transfer
import FormalEVM.DSL.Examples.LiquidityTotal

namespace FormalEVM.Liquidity.LP
open World World.Execution World.Calls DSL.Examples.Liquidity
set_option maxRecDepth 12000
set_option maxHeartbeats 800000
attribute [local irreducible] arg

def toAccount (f : Frame) := arg (Pure.input f) 4
def quantity (f : Frame) := arg (Pure.input f) 36

/-- The exact patch also fixes all warm slots and the signed refund delta.
    Receipt lists the frame properties needed to compose this execution with
    the next operation on the same pool. -/
structure Receipt (j : State) (f : Frame) (s : DSL.State) (out : Outcome) (t : DSL.State) : Prop where
  returned : out.exit = .returned (EVM.write 32 1)
  gas : out.gasLeft ≤ f.gas
  writes : f.readOnly = false
  relation : DSL.Examples.Liquidity.admits "transfer"
    {args := [toAccount f,quantity f],sender := f.sender.val,read := s,static := f.readOnly}
    [] (transferPlan f.sender.val (toAccount f) (quantity f)).toOutcome t
  valid : Valid t
  cap : S t ≤ 10^36
  model : Represents (project out.pending f.owner) t
  exactPatch : out.pending = patch j f.owner
    (post (project j f.owner) (context j f) (toAccount f) (quantity f))
  unchanged : ∀ a k, (a ≠ f.owner ∨ (k ≠ slotOf f.sender.val ∧ k ≠ slotOf (toAccount f))) →
    out.pending.ledger.state.current a k = j.ledger.state.current a k
  events : out.pending.ledger.state.logs = j.ledger.state.logs ++
    [⟨256,[topic,f.sender.val,toAccount f],EVM.write 32 (quantity f)⟩]
  noCalls : out.observed = []
  code : out.pending.ledger.code = j.ledger.code
  funds : out.pending.ledger.balance = j.ledger.balance
  nonces : out.pending.ledger.nonce = j.ledger.nonce
  checkpoint : out.pending.ledger.state.original = j.ledger.state.original
  transient : out.pending.ledger.state.transient = j.ledger.state.transient
  seen : out.pending.warm = j.warm
  depth : out.pending.depth = j.depth

theorem other_slot (st : EVM.Storage.State) (e : EVM.Storage.Env) (dst n k : Nat)
    (fromOther : k ≠ slotOf e.caller) (toOther : k ≠ slotOf dst) :
    (post st e dst n).current k = st.current k := by
  unfold post
  split
  · rfl
  split
  · rfl
  simp only [record,moved,EVM.Storage.State.store_other _ _ toOther,
    EVM.Storage.State.store_other _ _ fromOther]

variable {j : State} {f : Frame} {s : DSL.State}

private theorem accepted (pool : f.owner.val = 256) (ok : Decodes .transfer (Pure.input f))
    (rep : Represents (project j f.owner) s) (pre : Valid s) (cap : S s ≤ 10^36)
    (rw : f.readOnly = false)
    (h : f.sender.val ≠ 0 ∧ toAccount f ≠ 0 ∧ toAccount f ≠ 256 ∧ quantity f ≤ U s f.sender.val)
    (cost : Nat) :
    Receipt j f s
      ⟨patch j f.owner (post (project j f.owner) (context j f) (toAccount f) (quantity f)),
       .returned (EVM.write 32 1),f.gas-cost,[]⟩
      (transfer s f.sender.val (toAccount f) (quantity f)) := by
  have clean := (clean_iff _ _).mp ok.2.2 rfl
  rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff_lt (by decide : 0 < 2^160)] at clean
  have word : quantity f < 2^256 := by unfold quantity arg; exact EVM.read_lt 32 _
  refine ⟨rfl,Nat.sub_le ..,rw,?_,pre.transfer _ h.2.2.2,cap,?_,rfl,?_,?_,
          rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · rw [rw]
    exact ((success_iff pre f.sender.isLt).mpr
      ⟨_,.transfer clean word h.1 h.2.1 h.2.2.1 h.2.2.2,rfl⟩).1
  · simp only [project_patch]
    exact post_represents rep f.sender.isLt clean h.2.2.2
  · intro a k other
    by_cases self : a = f.owner
    · subst a
      have diff := other.resolve_left (fun ne => ne rfl)
      simp only [patch,↓reduceIte]
      exact other_slot _ (context j f) _ _ _ diff.1 diff.2
    · simp only [patch,ite_eq_right self]
  · rw [← pool]
    exact post_logs _ (context j f) _ _

/-- For any gas budget, an unlocked, decodable transfer either restores
    the entire journal or commits exactly the DSL transfer and its event. -/
theorem correct (native : precompile f.codeAt = false)
    (installed : j.ledger.code f.codeAt = code)
    (pool : f.owner.val = 256) (free : Free j f) (ok : Decodes .transfer (Pure.input f))
    (rep : Represents (project j f.owner) s) (pre : Valid s) (cap : S s ≤ 10^36) :
    ∃ out, run j f = some out ∧
      ((out.pending = j ∧ out.exit.success = false) ∨ ∃ t, Receipt j f s out t) := by
  have h := transfer_run native installed pool free ok rep pre cap
  dsimp only at h
  split at h
  · next permitted =>
    split at h
    · exact ⟨_,h,.inl ⟨rfl,rfl⟩⟩
    next writable =>
      obtain ⟨cost,need,_,priced⟩ := h
      split at priced
      · exact ⟨_,priced,.inl ⟨rfl,rfl⟩⟩
      exact ⟨_,priced,.inr ⟨_,accepted pool ok rep pre cap (by simpa using writable) permitted cost⟩⟩
  · obtain ⟨cost,priced⟩ := h
    split at priced <;> exact ⟨_,priced,.inl ⟨rfl,rfl⟩⟩

end FormalEVM.Liquidity.LP

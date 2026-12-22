import Hence.IR.Auto.Batch.Deploy
import Hence.IR.Auto.Deploy
import Hence.DSL.Source.Factory

namespace Hence.IR.Auto
open EVM

/-- A constructor is universally quantified over its declared ABI.
    The deployment image does not contain any concrete arguments. -/
structure Constructed (raw : List Nat) (d : DSL.Contract) (entry : DSL.Method)
    (layout : Layout) (bindings : Batch.Schedule) (init rt : Bytes)
    (runtimeClaim : Prop := Runtime d layout rt) : Prop where
  source : DSL.Source.Factory.Translation raw ⟨⟨d,[]⟩,entry⟩
  size : init.length + 32*entry.inputs.length ≤ 49152
  creation : ∀ data sender addr value gas access, sender < 2^160 →
    Deployment.run (init ++ data) sender addr value gas access =
      Batch.receipt init rt entry.inputs bindings data sender addr value gas access
  rejects : ∀ sender args, sender < 2^160 → entry.toSignature.accepts args = true →
    Batch.Pairwise.clean bindings.distinct sender args = false →
    DSL.Source.Factory.initializes ⟨⟨d,[]⟩,entry⟩ sender args [] {result := .failure .empty} DSL.empty
  initializes : ∀ sender addr access args, sender < 2^160 → entry.toSignature.accepts args = true →
    Batch.Pairwise.clean bindings.distinct sender args = true →
    let s := Batch.apply sender args (bindings.atSender sender args) (Deployment.initial addr access)
    DSL.Source.Factory.initializes ⟨⟨d,[]⟩,entry⟩ sender args [] {result := .success 0} (state layout s)
      ∧ Good d layout s
  runtime : runtimeClaim
  safe : bindings.safe entry.inputs
  inBounds : ∀ k ∈ bindings.fixed.map Batch.Binding.key, k ∈ occupied layout
  fields : ∀ b ∈ bindings.fields, Genesis.Endow.base b.key ∈ (banks layout).map Prod.snd ∧
    Genesis.Endow.base b.key + 2^160 ≤ modulus

namespace Constructed
variable {raw d entry layout bindings init rt}

theorem created {R : Prop} (v : Constructed raw d entry layout bindings init rt R)
    {data sender addr value gas access code s paid} (caller : sender < 2^160)
    (ok : Deployment.run (init ++ data) sender addr value gas access = .created code s paid) :
    let args := Batch.decode entry.inputs.length data
    value = 0 ∧ data.length = 32*entry.inputs.length ∧ entry.toSignature.accepts args = true ∧
      Batch.Pairwise.clean bindings.distinct sender args = true ∧ code = rt ∧ s = Batch.apply sender args (bindings.atSender sender args) (Deployment.initial addr access) := by
  rw [v.creation _ _ _ _ _ _ caller] at ok
  simp only [Batch.receipt, Deployment.install, Deployment.reject] at ok
  split at ok
  · cases ok
  split at ok
  · next valid =>
    split at ok
    · next bound =>
      split at ok
      · next passed =>
        split at ok
        · cases ok
        split at ok
        · cases ok
        cases ok
        exact ⟨valid.1,valid.2,bound,passed,rfl,rfl⟩
      · split at ok <;> first | cases ok | split at ok <;> cases ok
    · split at ok <;> first | cases ok | split at ok <;> cases ok
  · split at ok <;> first | cases ok | split at ok <;> cases ok

theorem installed (v : Constructed raw d entry layout bindings init rt)
    {data sender addr value gas access code s paid} (caller : sender < 2^160)
    (ok : Deployment.run (init ++ data) sender addr value gas access = .created code s paid) :
    let args := Batch.decode entry.inputs.length data
    value = 0 ∧ data.length = 32*entry.inputs.length ∧ entry.toSignature.accepts args = true ∧
      code = rt ∧ DSL.Source.Factory.initializes ⟨⟨d,[]⟩,entry⟩ sender args [] {result := .success 0}
        (state layout s) ∧ Good d layout s ∧ Runtime d layout code := by
  obtain ⟨rfl,size,bound,passed,rfl,rfl⟩ := v.created caller ok
  have h := v.initializes sender addr access _ caller bound passed
  exact ⟨rfl,size,bound,rfl,h.1,h.2,v.runtime⟩

/-- Every ABI-valid tuple passing the declared checks can be deployed. The bound counts the actual
    access list and word contents, including zero bytes and zero stores. -/
theorem progress {R : Prop} (v : Constructed raw d entry layout bindings init rt R)
    (sender addr : Nat) (args : List Nat) (access : Deployment.AccessList)
    (caller : sender < 2^160) (valid : entry.toSignature.accepts args = true)
    (passed : Batch.Pairwise.clean bindings.distinct sender args = true) :
    let s := Deployment.initial addr access
    let data := Batch.encode args
    let base := Deployment.base (init ++ data) + Deployment.accessFee access
    let required := base + Batch.cost rt entry.inputs bindings args sender s + Deployment.deposit rt
    ∀ gas ≥ required, Deployment.run (init ++ data) sender addr 0 gas access =
      .created rt (Batch.apply sender args (bindings.atSender sender args) s) required := by
  have clean : Batch.clean entry.inputs args = true := valid
  have len : args.length = entry.inputs.length := (eq_of_beq (Bool.and_eq_true_iff.mp clean).1).symm
  have small := v.size
  dsimp only
  intro gas enough
  rw [v.creation _ _ _ _ _ _ caller]
  simp only [Batch.receipt,Batch.roundtrip clean,List.length_append,Batch.encode_length,len,
    Nat.not_lt_of_ge small,clean,passed,and_self,Deployment.install,Nat.not_lt_of_ge enough,↓reduceIte]
  rw [ite_eq_right (by omega)]

/-- An ABI-valid tuple failing a declared check reverts at its exact cost.
    The source must produce the same failure with an unchanged empty state. -/
theorem denied {R : Prop} (v : Constructed raw d entry layout bindings init rt R)
    (sender addr : Nat) (args : List Nat) (access : Deployment.AccessList)
    (caller : sender < 2^160) (valid : entry.toSignature.accepts args = true)
    (failed : Batch.Pairwise.clean bindings.distinct sender args = false) :
    let data := Batch.encode args
    let base := Deployment.base (init ++ data) + Deployment.accessFee access
    let required := base + (29 + Batch.loadFee (rt.length + 32*entry.inputs.length) +
      Batch.checks entry.inputs args + Batch.Pairwise.checks sender args bindings.distinct + 5)
    DSL.Source.Factory.initializes ⟨⟨d,[]⟩,entry⟩ sender args [] {result := .failure .empty} DSL.empty ∧
    ∀ gas ≥ required, Deployment.run (init ++ data) sender addr 0 gas access = .reverted [] required := by
  have clean : Batch.clean entry.inputs args = true := valid
  have len : args.length = entry.inputs.length := (eq_of_beq (Bool.and_eq_true_iff.mp clean).1).symm
  have small := v.size
  dsimp only
  refine ⟨v.rejects sender args caller valid failed,?_⟩
  intro gas enough
  rw [v.creation _ _ _ _ _ _ caller]
  simp only [Batch.receipt,Batch.roundtrip clean,List.length_append,Batch.encode_length,len,
    Nat.not_lt_of_ge small,clean,failed,Bool.false_eq_true,and_self,Deployment.reject,Nat.not_lt_of_ge enough,↓reduceIte]
  split <;> first | rfl | omega

end Constructed
end Hence.IR.Auto

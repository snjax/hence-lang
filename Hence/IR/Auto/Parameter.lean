import Hence.IR.Auto.Parameter.Deploy
import Hence.IR.Auto.Deploy
import Hence.DSL.Source.Factory

namespace Hence.IR.Auto
open EVM

/-- A single compiled deployment image for every constructor argument.
    The runtime can be dispatched only after a successful construction.
    The ABI width in the DSL controls the on-chain argument check. -/
structure Parameterized (raw : List Nat) (d : DSL.Contract) (entry : DSL.Method)
    (layout : Layout) (key bits : Nat) (init rt : Bytes)
    (runtimeClaim : Prop := Runtime d layout rt) : Prop where
  source : DSL.Source.Factory.Translation raw ⟨⟨d,[]⟩,entry⟩
  signature : bits = 160 ∧ entry.inputs = [.address] ∨ bits = 256 ∧ entry.inputs = [.uint]
  size : init.length + 32 ≤ 49152
  creation : ∀ data sender addr value gas access,
    Deployment.run (init ++ data) sender addr value gas access =
      Parameter.receipt init rt key bits data addr value gas access
  initializes : ∀ sender addr access x, sender < 2^160 → x < 2^bits →
    let s := (Deployment.initial addr access).store {} key x
    DSL.Source.Factory.initializes ⟨⟨d,[]⟩,entry⟩ sender [x] [] {result := .success 0} (state layout s)
      ∧ Good d layout s
  runtime : runtimeClaim
  inBounds : key ∈ occupied layout

namespace Parameterized
variable {raw d entry layout k bits init rt}

theorem created {R : Prop} (v : Parameterized raw d entry layout k bits init rt R)
    {data sender addr value gas access code s paid}
    (ok : Deployment.run (init ++ data) sender addr value gas access = .created code s paid) :
    let x := EVM.read 32 data
    value = 0 ∧ data.length = 32 ∧ x < 2^bits ∧ code = rt ∧
      s = (Deployment.initial addr access).store {} k x := by
  rw [v.creation] at ok
  simp only [Parameter.receipt, Deployment.install, Deployment.reject] at ok
  split at ok
  · cases ok
  split at ok
  · next valid =>
    split at ok
    · next bound =>
      split at ok
      · cases ok
      split at ok
      · cases ok
      cases ok
      exact ⟨valid.1,valid.2,bound,rfl,rfl⟩
    · split at ok <;> first | cases ok | split at ok <;> cases ok
  · split at ok <;> first | cases ok | split at ok <;> cases ok

theorem installed (v : Parameterized raw d entry layout k bits init rt)
    {data sender addr value gas access code s paid} (caller : sender < 2^160)
    (ok : Deployment.run (init ++ data) sender addr value gas access = .created code s paid) :
    let x := EVM.read 32 data
    value = 0 ∧ data.length = 32 ∧ x < 2^bits ∧ code = rt ∧
      DSL.Source.Factory.initializes ⟨⟨d,[]⟩,entry⟩ sender [x] [] {result := .success 0} (state layout s)
      ∧ Good d layout s ∧ Runtime d layout code := by
  obtain ⟨rfl,size,bound,rfl,rfl⟩ := v.created ok
  have h := v.initializes sender addr access _ caller bound
  exact ⟨rfl,size,bound,rfl,h.1,h.2,v.runtime⟩

/-- A canonical argument cannot be rejected at a sufficient budget. -/
theorem progress {R : Prop} (v : Parameterized raw d entry layout k bits init rt R)
    (sender addr x : Nat) (access : Deployment.AccessList) (bound : x < 2^bits) :
    let s := Deployment.initial addr access
    let base := Deployment.base (init ++ write 32 x) + Deployment.accessFee access
    let paid := 26 + Parameter.loadFee rt.length + Parameter.guardFee bits
    let required := base + Parameter.spent paid k x s + Deployment.deposit rt
    ∀ gas ≥ required, Deployment.run (init ++ write 32 x) sender addr 0 gas access =
      .created rt (s.store {} k x) required := by
  have small := v.size
  have word : x < 256^32 := by
    rcases v.signature with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  dsimp only
  intro gas enough
  rw [v.creation]
  simp only [Parameter.receipt,EVM.read_write,Nat.mod_eq_of_lt word,List.length_append,
    EVM.write_length,Nat.not_lt_of_ge small,bound,and_self,Deployment.install,
    Nat.not_lt_of_ge enough,↓reduceIte]
  rw [ite_eq_right (by omega)]

end Parameterized
end Hence.IR.Auto

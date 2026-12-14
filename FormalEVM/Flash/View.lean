import FormalEVM.Flash.Guard
import FormalEVM.DSL.Pure

namespace FormalEVM.Flash.View
open World World.Execution
set_option maxRecDepth 12000
set_option maxHeartbeats 450000

def price (s : EVM.Storage.State) := EVM.Storage.sloadCost (s.warm 0) + 13

section
open EVM
private theorem path (i : Input) (e : Storage.Env) (s : Storage.State) :
    Storage.Plain code i e ⟨65,[0],[]⟩ s (price s)
      ⟨71,[0,32],write 32 (s.current 0)⟩ (s.touch 0) := by
  have load : Storage.Plain code i e ⟨65,[0],[]⟩ s (Storage.sloadCost (s.warm 0))
      ⟨66,[s.current 0],[]⟩ (s.touch 0) := Storage.loadStep rfl (by simp)
  refine Storage.join load (k := 13) ?_
  refine Storage.first (g := 2) (b := ⟨67,[0,s.current 0],[]⟩) (t := s.touch 0)
    rfl (by simp) ?_
  refine Storage.first (g := 6) (b := ⟨68,[],write 32 (s.current 0)⟩) (t := s.touch 0)
    (Storage.mstore (n := 0) rfl (by simp) (by decide) rfl) (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨70,[32],write 32 (s.current 0)⟩) (t := s.touch 0)
    rfl (by simp) ?_
  refine Storage.first (g := 2) (b := ⟨71,[0,32],write 32 (s.current 0)⟩) (t := s.touch 0)
    rfl (by simp) ?_
  exact Storage.Path.refl _ _

private theorem last (n : Nat) (i : Input) :
    EVM.step code i ⟨71,[0,32],write 32 n⟩ = .halt 0 false (write 32 n) := by
  change Action.halt (expand (write 32 n) 0 32) false (slice (write 32 n) 0 32) = _
  simp [expand,slice,List.take_of_length_le]
end

def fees (z : DSL.State) := z (.scalar "fees")

def Matches (j : State) (f : Frame) (z : DSL.State) :=
  (project j f.owner).current 0 = fees z ∧ fees z < EVM.modulus

def charge (j : State) (f : Frame) := entryCost .fees + price (project j f.owner)

def receipt (j : State) (f : Frame) (z : DSL.State) : Outcome :=
  if f.gas < charge j f then ⟨j,.exception,0,[]⟩
  else ⟨patch j f.owner ((project j f.owner).touch 0),.returned (EVM.write 32 (fees z)),
    f.gas-charge j f,[]⟩

def Spec (j : State) (f : Frame) (z : DSL.State) : Prop :=
  (∀ out t, DSL.Examples.Flash.admits "feesPaid"
    {read := z,sender := f.sender.val,static := f.readOnly} [] out t ↔
      out = {result := .success (fees z)} ∧ t = z) ∧
  run j f = some (receipt j f z) ∧ (receipt j f z).pending.ledger = j.ledger

variable {j : State} {f : Frame} {z : DSL.State}

private theorem model (rep : Matches j f z) (out : DSL.Outcome) (t : DSL.State) :
    DSL.Examples.Flash.admits "feesPaid"
    {read := z,sender := f.sender.val,static := f.readOnly} [] out t ↔
      out = {result := .success (fees z)} ∧ t = z := by
  let m := (DSL.Examples.Flash.method "feesPaid").getD DSL.Examples.Flash.initializer
  have sender : DSL.Ty.address.fits f.sender.val = true := by simp [DSL.Ty.fits,f.sender.isLt]
  have inv := DSL.Contract.stateless_invariant (contract := DSL.Examples.Flash) rfl rfl
  rw [DSL.Contract.admits_pure_iff (m := m) (by decide +kernel) rfl rfl rfl sender (inv z)]
  have fits : z (.scalar "fees") < 2^256 := rep.2
  simp [m,DSL.Examples.Flash,DSL.Contract.method,DSL.Method.outputValue,DSL.Expr.output,
    DSL.Expr.eval,DSL.Outcome.ofValue,DSL.Ty.fits,fits,fees]

theorem runExact (native : Calls.precompile f.codeAt = false)
    (installed : j.ledger.code f.codeAt = code)
    (rep : (project j f.owner).current 0 = fees z)
    (ok : Allowed (phaseWord j f) f .fees) :
    run j f = some (receipt j f z) ∧ (receipt j f z).pending.ledger = j.ledger := by
  constructor
  · let p := beginBody j f .fees
    let st := project j f.owner
    let b : EVM.Frame := ⟨71,[0,32],EVM.write 32 (fees z)⟩
    let q := applyStorage p (price st) b (st.touch 0)
    have tail : Straight p (price st) q := by
      apply Straight.storage
      rw [show image p = code from installed]
      have h := path (Pure.input f) (context j f) st
      rw [show st.current 0 = fees z from rep] at h
      exact h
    have steps := (enter installed ok).trans tail
    unfold receipt
    split
    next low => exact run_of_path native (.refl _) (steps.low low j)
    next high =>
      have stop := halt_pure (p := q) (revert := false) (cost := 0)
        (data := EVM.write 32 (fees z)) (by
          rw [show image q = code from installed]; exact last _ _) (Nat.zero_le _)
      have h := run_of_path native (steps.path (Nat.le_of_not_gt high)) (halt stop j)
      have gas : q.env.gas - 0 = f.gas - charge j f := by
        change f.gas - 102 - 82 - price st - 0 = f.gas - (184 + price st)
        simp only [Nat.sub_zero,Nat.sub_sub]
      rw [gas] at h
      exact h
  · unfold receipt
    split
    · rfl
    exact congrArg (·.ledger) (patch_project j f.owner)

theorem checked (native : Calls.precompile f.codeAt = false)
    (installed : j.ledger.code f.codeAt = code) (rep : Matches j f z)
    (ok : Allowed (phaseWord j f) f .fees) : Spec j f z := by
  exact ⟨model rep,runExact native installed rep.1 ok⟩

end FormalEVM.Flash.View

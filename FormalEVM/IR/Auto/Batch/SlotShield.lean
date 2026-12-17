import FormalEVM.IR.Auto.Batch.Activation

/-! A local initializer may populate metadata and scalar words. Check every
    storage instruction on its concrete path against a protected domain,
    and derive preservation for *all* keys, including unqueried ones. -/
namespace FormalEVM.IR.Auto.Batch.ProjectReplay.Shield
open World World.Execution

abbrev Domain := Nat → Bool

def Clear (locked : Domain) (current : Nat → Nat) :=
  ∀ k, locked k = true → current k = 0

def permits (locked : Domain) (code : EVM.Bytes) (f : EVM.Frame) :=
  (code[f.pc]?.getD 0).toNat != 0x55 || !locked (f.stack.headD 0)

variable {locked : Domain} {code : EVM.Bytes} {i : EVM.Input} {e : EVM.Storage.Env}
    {s t : EVM.Storage.State} {a b : EVM.Frame} {g guard : Nat}

set_option maxHeartbeats 800000 in
private theorem preserve (step : EVM.Storage.step code i e a s = .next g guard b t)
    (ok : permits locked code a = true) (pre : Clear locked s.current) :
    Clear locked t.current := by
  rw [EVM.Storage.step] at step
  split at step <;> try contradiction
  · cases step; exact pre
  unfold EVM.Storage.extra at step
  dsimp only at step
  split at step <;> (try split at step) <;> (try split at step) <;> (try split at step) <;> cases step <;> try exact pre
  rename_i k v stk eq stkEq _
  simp only [permits,eq,stkEq,bne_self_eq_false,Bool.false_or,List.headD_cons,Bool.not_eq_true'] at ok
  intro key h
  have ne : key ≠ k := by rintro rfl; simp [h] at ok
  simp [EVM.Storage.State.store,ne,pre _ h]

def clean (locked : Domain) (code : EVM.Bytes) (i : EVM.Input) (e : EVM.Storage.Env) :
    Nat → Nat → EVM.Frame → EVM.Storage.State → Bool
  | 0, _, _, _ => false
  | n+1, gas, f, st =>
    match EVM.Storage.step code i e f st with
    | .next cost sentry cpu post =>
      if gas < cost ∨ gas < sentry ∨ cpu.stack.length > 1024 then false
      else permits locked code f && clean locked code i e n (gas-cost) cpu post
    | .halt cost false _ => decide (cost ≤ gas)
    | _ => false

private theorem clean_ok {fuel gas : Nat} (entry : EVM.Storage.State)
    (ok : clean locked code i e fuel gas a s = true) (pre : Clear locked s.current) :
    ∃ data left post, EVM.Storage.drive code i e entry fuel gas a s =
      (.done false data left,post) ∧ Clear locked post.current := by
  induction fuel generalizing gas a s with
  | zero => contradiction
  | succ n ih =>
    rw [clean] at ok
    rw [EVM.Storage.drive]
    cases h : EVM.Storage.step code i e a s <;> rw [h] at ok <;> simp only at ok ⊢ <;> try contradiction
    case next =>
      split at ok <;> try contradiction
      rw [ite_eq_right ‹_›]
      obtain ⟨allowed,tail⟩ := Bool.and_eq_true _ _ |>.mp ok
      exact ih tail (preserve h allowed pre)
    case halt cost reverted data =>
      cases reverted <;> try contradiction
      rw [ite_eq_right (Nat.not_lt_of_ge (of_decide_eq_true ok))]
      exact ⟨_,_,_,rfl,pre⟩

def checkFrame (locked : Domain) (j : State) (f : Frame) :=
  clean locked (j.ledger.code f.codeAt) (Pure.input f) (context j f)
    (f.gas+1) f.gas {} (project j f.owner)

theorem checked {j : State} {f : Frame} (ok : checkFrame locked j f = true)
    (pre : Clear locked (project j f.owner).current) :
    ∃ data left post, eval j (start j f) = some ⟨patch j f.owner post,.returned data,left,[]⟩ ∧
      Clear locked post.current := by
  obtain ⟨data,left,post,path,h⟩ := clean_ok (project j f.owner) ok pre
  exact ⟨data,left,post,eval_storage_at (f := f) path (by intro contra; cases contra),h⟩

def checkCreate (locked : Domain) (boot : EVM.Bytes) (r : Creation.Request) :=
  checkFrame locked (Creation.journal boot r) (Creation.beginFrame boot r).env

theorem created {boot : EVM.Bytes} {r : Creation.Request}
    (ok : checkCreate locked boot r = true)
    (ran : Creation.run boot r = .created code t g) : Clear locked t.current := by
  obtain ⟨data,left,post,path,h⟩ := checked ok (by intro k _; rfl)
  change eval _ (Creation.beginFrame boot r) = some ⟨patch _ r.addr post,.returned data,left,[]⟩ at path
  unfold Creation.run at ran
  split at ran <;> try contradiction
  rw [path] at ran
  simp only [Creation.settle, EVM.Deployment.finish,project_patch] at ran
  split at ran <;> cases ran
  exact h

end FormalEVM.IR.Auto.Batch.ProjectReplay.Shield

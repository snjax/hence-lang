import Hence.Core.Spec.Fixed
import Hence.Core.Sound.Time
import Hence.Core.Sound.Open

/-!
A table that no method writes keeps the values that the constructor gave it. Other contracts may
answer anything and call back during a call, and assumptions about them are not needed.
-/
namespace Hence.Core
open EVM (Bytes Hash)
open World hiding Bytes
open World.Execution Storage Sound

variable {P : Package} {T : String} {me : Address}

/-- Everything that happens in one transaction, by calls at any depth. -/
theorem Package.Moves.fixed (h : P.spec.fixed T = true) {now : Nat} {d : Doors} {s t : Spec.State}
    (moves : P.Moves me now d s t) : Spec.Same T s t := by
  induction moves using Package.Moves.rec (motive_2 := fun f r _ => ∀ s, f.Leaves T s → Spec.Same T s r.state) with
  | refl => exact fun _ => rfl
  | @step d s t r c i _ _ _ ihf ihr =>
    refine (ihf s ?_).trans ihr
    have enter := Spec.fixed_leaves h s c i
    unfold Package.turn
    split
    · exact enter
    · unfold Spec.reenter
      split
      · split
        · exact enter
        · trivial
      · trivial
  | done => rename_i s leaves; exact leaves
  | shut s' a _ ih => rename_i s leaves; exact ih s (leaves s' a)
  | window _ a _ ihm ihr => rename_i s leaves; exact leaves.1.trans (ihm.trans (ihr _ (leaves.2 _ a)))

/-- Every state that the specification allows has the values of a successful constructor call. -/
theorem Open.Reached.fixed (h : P.spec.fixed T = true) {s : Spec.State} (past : Open.Reached P me s) :
    ∃ (now : Nat) (c : Spec.Ctx) (args : List Nat) (r : Spec.Outcome), Genuine me now c ∧
      Spec.accepts P.spec.creation.inputs args = true ∧ (P.spec.create c args).Permits [] (.success r) ∧
      Spec.Same T r.state s := by
  induction past with
  | born real typed flow => exact ⟨_,_,_,_,real,typed,flow,fun _ => rfl⟩
  | later _ moves ih => obtain ⟨now,c,args,r,real,typed,flow,same⟩ := ih; exact ⟨now,c,args,r,real,typed,flow,same.trans (moves.fixed h)⟩

theorem Package.Explains.fixed [Hash] {asked : List Bytes} (h : P.spec.fixed T = true) (txs : List Transaction)
    {s₀ s : Spec.State} (now : Spec.Same T s₀ s) (explains : P.Explains asked me txs s) :
    P.Endures (fun s _ => Spec.Same T s₀ s) asked me txs s := by
  induction txs generalizing s with
  | nil => trivial
  | cons i rest ih =>
    obtain ⟨waits,runs⟩ := explains
    refine ⟨now,waits,fun a ran => ?_⟩
    obtain ⟨t,answers,tail⟩ := runs a ran
    have after := now.trans (answers.moves.fixed h)
    refine ⟨t,answers,after,fun other v m e b called => ?_,ih after tail⟩
    obtain ⟨u,moves,at_⟩ := answers.reached other v m e b called
    exact ⟨u,now.trans (moves.fixed h),at_⟩

/-- For the deployed contract: `r` is the result of its own constructor call, and the storage has the
    values of `r` before and after every transaction and at every call that a transaction to somebody
    else makes. -/
theorem Package.Conforms.fixed [H : Hash] {init : Bytes} {need : Nat} {o : Order} {txs : List Transaction}
    (conforms : P.Conforms init need o txs) (h : P.spec.fixed T = true)
    (ok : o.Lawful) (args : Spec.accepts P.spec.creation.inputs o.args = true)
    (timed : P.Ticks (blockTime o.world) ∧ P.Timed txs) {j : Execution.State}
    (made : birth o (P.initcode init o) = some (.created j)) (lawful : Lawful o.me txs j) :
    ∃ asked r, ¬ Collides H P.layout.fieldBits asked ∧
      (P.spec.create (ctx (o.entry (P.initcode init o)) (o.frame (P.initcode init o))) o.args).Permits
        [] (.success r) ∧
      P.At asked (account o.me j) (.idle r.state) ∧
      P.Endures (fun s _ => Spec.Same T r.state s) asked o.me txs r.state := by
  obtain ⟨asked,b,done,safe,how,_,history⟩ := conforms ok args timed.1
  rw [made] at done
  cases done
  cases how with
  | done j r flow logs ready =>
    exact ⟨asked,r,safe,flow,ready,((history j rfl lawful timed.2).2 _ ready).fixed h txs fun _ => rfl⟩

end Hence.Core

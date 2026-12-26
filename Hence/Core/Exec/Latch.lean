import Hence.Core.Exec.Commit
import Hence.Core.Spec.Latched

/-! What a commit before a call with open methods says about the tables after the call: those that no open method can
write, and those behind a lock in the storage that is closed meanwhile. -/
namespace Hence.Core.Exec
open Spec

/-- What the commit made of an entry. -/
theorem commit_reaches {p : Core.Spec} {us : List Update} {s t : State} (ok : commit p false s us = .ok t) (T : String)
    (ks : List Nat) : Reaches us s t (T,ks) := by
  unfold commit at ok
  split at ok
  · next e => cases ok; rw [e.1]; rfl
  split at ok
  · contradiction
  split at ok
  · contradiction
  split at ok
  · split at ok
    · next e => cases ok; exact e.choose_spec.1.1 T ks
    · split at ok <;> contradiction
  · dsimp only at ok
    split at ok
    · contradiction
    split at ok
    · next sol => cases ok; exact sol.1 T ks
    · contradiction

private theorem reaches_after {us : List Update} {s t st : State} {T : String} {ks : List Nat} (h : Reaches us s t (T,ks))
    (same : st T ks = t T ks) : Reaches us s st (T,ks) := by
  unfold Reaches at h ⊢; dsimp only at h ⊢; rwa [same]

/-- An entry of a table that no open method can write is after the call what the commit before the call made of it. -/
theorem opened_reaches {p : Core.Spec} {ms : List String} {us : List Update} {s st : State}
    {t : State} (ok : commit p false s us = .ok t) (still : p.Stills ms t st) (T : String) (ks : List Nat)
    (shut : p.sealed ms T = true) : Reaches us s st (T,ks) :=
  reaches_after (commit_reaches ok T ks) (still.sealed T shut ks)

/-- The state in which these fields have these numbers, and every other field is zero. -/
def numbered (known : List (String × Nat)) : State := fun F _ => (known.lookup F).getD 0

/-- The numbers of its fields decide that a lock is closed. -/
def shuts (known : List (String × Nat)) (es : List Expr) : Bool :=
  es.all fun e => e.flat && e.fields.all (fun F => (known.lookup F).isSome) && e.eval (numbered known) nobody [] == some 0

private theorem lookup_mem {known : List (String × Nat)} {F : String} {n : Nat} (e : known.lookup F = some n) : (F,n) ∈ known := by
  induction known with
  | nil => cases e
  | cons x xs ih =>
    obtain ⟨G,k⟩ := x
    rw [List.lookup_cons] at e
    split at e
    · next same => cases e; rw [eq_of_beq same]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih e)

theorem shuts_shut {known : List (String × Nat)} {es : List Expr} {t : State} (h : shuts known es = true)
    (is : ∀ x ∈ known, t x.1 [] = x.2) : Shut es t := by
  intro e m
  unfold shuts at h
  simp only [List.all_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨flat,has⟩,no⟩ := h e m
  refine (Expr.flat_eval (s := numbered known) (c := nobody) (env := []) e flat fun F f => ?_).trans no
  obtain ⟨n,e⟩ := Option.isSome_iff_exists.mp (has F f)
  exact (is _ (lookup_mem e)).trans (by unfold numbered; rw [e]; rfl)

/-- The same behind a lock of the storage that is closed now, for the tables behind it and the fields of the lock. -/
theorem latched_reaches {p : Core.Spec} {ms : List String} {us : List Update} {s st : State}
    {t : State} (ok : commit p false s us = .ok t) (still : p.Stills ms t st) {known : List (String × Nat)} {es : List Expr}
    (is : ∀ x ∈ known, t x.1 [] = x.2) (no : shuts known es = true) (T : String) (ks : List Nat)
    (shut : p.latched es T = true) : Reaches us s st (T,ks) :=
  reaches_after (commit_reaches ok T ks) (still.latched es T shut (shuts_shut no is) T List.mem_cons_self ks)

theorem none_left {α : Type} {p : α → Prop} : ∀ x ∈ ([] : List α), p x := nofun

theorem one_more {α : Type} {p : α → Prop} {a : α} {l : List α} (h : p a) (hs : ∀ x ∈ l, p x) : ∀ x ∈ a :: l, p x :=
  List.forall_mem_cons.mpr ⟨h,hs⟩

theorem latched_field {p : Core.Spec} {ms : List String} {st t : State} (still : p.Stills ms t st)
    {known : List (String × Nat)} {es : List Expr} (is : ∀ x ∈ known, t x.1 [] = x.2) (no : shuts known es = true) {T : String}
    (shut : p.latched es T = true) (F : String) (n : Nat) (here : known.contains (F,n) = true)
    (own : (Core.Spec.behind es T).contains F = true) : st F [] = n :=
  (still.latched es T shut (shuts_shut no is) F (by simpa using own) []).trans (is _ (by simpa using here))

end Hence.Core.Exec

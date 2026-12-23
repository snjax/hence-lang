import Hence.Core.Sound.Calls

/-! An account whose own frames may run other code for it.

`Disciplined` asks every frame of the account to run the code of the account.
A contract that hands its calls to a later version does not do that: its frame
makes a delegate call. Here the rules may speak about the codes of all accounts,
which no call changes, and a frame of the account answers for the code it hands
the call to. The calls that a transaction makes are recorded, also when they are
undone. So the condition on the code that runs is one about this record. -/
namespace Hence.Core.Sound
open EVM (Bytes Hash)
open World hiding Bytes
open World.Calls World.Execution Storage

variable [H : Hash] {me : Address} {j entry : State} {p q : Process} {t : Call} {a b : Outcome} {f : Frame}
  {asked : List Bytes} {R : Rules} {codes : Address → Bytes} {Clean : Observation → Prop}

/-- What a frame has seen stays in the record. -/
theorem recorded {n : Nat} (done : drive entry n p = some a) : ∀ o ∈ p.observations, o ∈ a.observed := by
  induction n generalizing p with
  | zero => contradiction
  | succ n ih =>
    rw [drive] at done
    cases act : step p with
    | unsupported => rw [act] at done; contradiction
    | halt => rw [act] at done; cases done; exact fun _ m => m
    | next q => rw [act] at done; rw [← historyNext act]; exact ih done
    | enter t =>
      rw [act] at done
      dsimp only at done
      split at done
      · contradiction
      cases child : drive t.entry n (start t.entry t.child) with
      | none => rw [child] at done; contradiction
      | some b =>
        rw [child] at done
        intro o m
        refine ih (p := resume t b) done o ?_
        change o ∈ t.suspended.observations ++ _
        rw [historyEnter act]
        exact List.mem_append_left _ m

/-- The record of a call contains the call and everything below it. -/
theorem recorded_child (done : eval entry (resume t b) = some a) :
    ∀ o ∈ ⟨t.msg.kind,t.child,b.exit,b.gasLeft⟩ :: b.observed, o ∈ a.observed := fun o m =>
  recorded done o (List.mem_append_right _ m)

/-- What has to be shown about the frames of the account, and nothing else. -/
structure Hosted (me : Address) (asked : List Bytes) (codes : Address → Bytes) (Clean : Observation → Prop)
    (R : Rules) : Prop where
  refl : ∀ s, R.Rel s s
  trans : ∀ {s u v}, R.Rel s u → R.Rel u v → R.Rel s v
  credit : ∀ {s} v, R.Inv s → R.Inv (s.credit v) ∧ R.Rel s (s.credit v)
  frame : ∀ {j : State} {f : Frame} {a : Outcome}, Own me f → Sane j f → j.ledger.code = codes →
    R.Inv (account me j) → (∀ x ∈ hashed j (start j f), x ∈ asked) → run j f = some a →
    (∀ o ∈ a.observed, Clean o) → Kept R me j f a

/-- `Kept` for all calls with less than the given gas. -/
private def Lower (me : Address) (asked : List Bytes) (codes : Address → Bytes) (Clean : Observation → Prop)
    (R : Rules) (gas : Nat) : Prop :=
  ∀ {e : State} {c : Frame} {b : Outcome}, c.gas < gas → Routed me c → Sane e c → e.ledger.code = codes →
    R.Inv (account me e) → (∀ x ∈ hashed e (start e c), x ∈ asked) → run e c = some b →
    (∀ o ∈ b.observed, Clean o) → Kept R me e c b

private theorem foreign_walk {gas : Nat} (D : Hosted me asked codes Clean R)
    (ih : Lower me asked codes Clean R gas) (fuel : Nat) (p : Process) (a : Outcome)
    (low : p.env.gas < fuel) (cap : p.env.gas ≤ gas) (fit : Fit p) (foreign : p.env.owner ≠ me)
    (code : p.journal.ledger.code = codes)
    (first : R.Inv (account me entry)) (inv : R.Inv (account me p.journal))
    (rel : R.Rel (account me entry) (account me p.journal))
    (known : ∀ x ∈ hashed entry p, x ∈ asked) (done : eval entry p = some a) (clean : ∀ o ∈ a.observed, Clean o) :
    Watched (R.protect me) entry p a ∧ R.Inv (account me a.pending) ∧
      R.Rel (account me entry) (account me a.pending) := by
  induction fuel generalizing p with
  | zero => omega
  | succ n loop =>
    cases act : step p with
    | unsupported => rw [eval,drive,act] at done; contradiction
    | halt e left =>
      rw [halt act] at done
      cases done
      refine ⟨.halt act,?_⟩
      unfold close
      dsimp only
      split
      · exact ⟨inv,rel⟩
      · exact ⟨first,D.refl _⟩
    | next q =>
      have less := next_lt act
      obtain ⟨same,owner⟩ := foreign_next foreign act
      rw [eval_next act] at done
      have ⟨tree,rest⟩ := loop q (by omega) (by omega) (fit.next act) (owner ▸ foreign) ((next_code act).trans code)
        (same ▸ inv) (same ▸ rel) (fun x hx => known x (hashed_next act less x hx)) done
      exact ⟨.next act tree,rest⟩
    | enter t =>
      obtain ⟨routed,owner,same,v,paid⟩ := foreign_enter foreign act
      have ⟨inv',rel'⟩ := D.credit v inv
      have came := entered_step act
      rw [eval_enter came] at done
      cases ran : run t.entry t.child with
      | none => rw [ran] at done; contradiction
      | some b =>
        rw [ran] at done
        have cheap := child_gas came
        have less : (resume t b).env.gas < p.env.gas := decrease came (a := b) (metered ran)
        have below := recorded_child done
        have kept := ih (Nat.lt_of_lt_of_le cheap cap) routed (fit.enter act) ((child_code act).trans code) (paid ▸ inv')
          (fun x hx => known x (hashed_child act (run_native ran) cheap x hx)) ran
          (fun o m => clean o (below o (List.mem_cons_of_mem _ m)))
        have after : R.Inv (account me (resume t b).journal) ∧
            R.Rel (account me entry) (account me (resume t b).journal) := by
          rw [account_resume]
          split
          · exact ⟨kept.inv,D.trans rel (D.trans rel' (paid ▸ kept.rel))⟩
          · rw [same]; exact ⟨inv,rel⟩
        have ⟨tree,rest⟩ := loop (resume t b) (by omega) (by omega) (fit.resume act ran)
          (show t.suspended.env.owner ≠ me from owner ▸ foreign) ((resume_code act ran).trans code) after.1 after.2
          (fun x hx => known x (hashed_resume act ran cheap less x hx)) done
        exact ⟨.enter act ⟨run_native ran,t.child.gas+1,run_eval ran⟩ kept.meets kept.nested tree,rest⟩

private theorem lower (D : Hosted me asked codes Clean R) (gas : Nat) : Lower me asked codes Clean R gas := by
  induction gas with
  | zero => intro _ _ _ h; omega
  | succ n ih =>
    intro e c b cheap routed sane code inv known ran clean
    by_cases own : c.owner = me
    · exact D.frame ⟨own,routed own⟩ sane code inv known ran clean
    · have ⟨tree,inv',rel⟩ := foreign_walk D ih _ _ _ (Nat.lt_succ_self _) (Nat.le_of_lt_succ cheap) sane.start own code inv inv
        (D.refl _) known (run_eval ran) clean
      exact ⟨fun h => absurd h.1 own,tree,inv',rel⟩

/-- Any call in any world, as long as the record is clean. -/
theorem Hosted.call (D : Hosted me asked codes Clean R) (routed : Routed me f) (sane : Sane j f)
    (code : j.ledger.code = codes) (inv : R.Inv (account me j)) (known : ∀ x ∈ hashed j (start j f), x ∈ asked)
    (ran : run j f = some a) (clean : ∀ o ∈ a.observed, Clean o) : Kept R me j f a :=
  lower D (f.gas+1) (Nat.lt_succ_self _) routed sane code inv known ran clean

end Hence.Core.Sound

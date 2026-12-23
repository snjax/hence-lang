import Hence.Core.Sound.Calls
import Hence.Core.Sound.Vacant

/-! A contract that can be in several stages, for example before and after an upgrade.

`Disciplined` asks every frame of the account to run the code of the account. A
contract that hands its calls to other code does not do that: its frame makes a
delegate call, and the called code runs for the account. Here a stage says what
the account and the code of the others look like. Only a call into the contract
can change the stage. A stage may also say nothing, for the time after an
upgrade to code that nobody has checked. Then nothing is claimed any more, but
the way into that stage is described like every other. -/
namespace Hence.Core.Sound
open EVM (Bytes Hash)
open World hiding Bytes
open World.Calls World.Execution Storage

variable {me : Address} {j k entry : State} {p q : Process} {t : Call} {a b : Outcome} {f : Frame}

/-- What other contracts can do: send ether to the account and create contracts. -/
structure Rests (me : Address) (j k : State) : Prop where
  account : ∃ v, account me k = (account me j).credit v
  code : ∀ x, j.ledger.code x ≠ [] → k.ledger.code x = j.ledger.code x

theorem Rests.of_eq (same : Sound.account me k = Sound.account me j) (code : k.ledger.code = j.ledger.code) : Rests me j k :=
  ⟨⟨0,same⟩,fun _ _ => by rw [code]⟩

variable [H : Hash]

/-- Existing code stays where it is, also when the outer frame creates a contract. -/
theorem top_code (h : LocalCreate.step p = .next q) (x : Address) (solid : p.journal.ledger.code x ≠ []) :
    q.journal.ledger.code x = p.journal.ledger.code x := by
  by_cases c : Creates p
  · unfold Creates at c
    rw [LocalCreate.step,ite_eq_left c] at h
    split at h
    · unfold LocalCreate.create at h
      dsimp only at h
      split at h
      · contradiction
      split at h
      · cases h; rfl
      split at h
      · cases h; rfl
      next free =>
      have ⟨_,_,_,_,world⟩ := finish_next h
      have other : x ≠ EVM.Create.address p.env.owner (p.journal.ledger.nonce p.env.owner) := by
        rintro rfl; exact free (.inr solid)
      rcases world with e | ⟨code,post,e⟩
      · rw [e]; rfl
      · rw [e]
        simp only [LocalCreate.install,ite_eq_right other]
        unfold Ledger.transfer
        split <;> rfl
    · contradiction
  · rw [step_plain c] at h; exact congrFun (next_code h) x

variable {Stage : Type} {asked : List Bytes} {At : State → Stage → Prop} {Later : Nat → Stage → Stage → Prop}
  {Meets : State → Frame → Outcome → Stage → Stage → Prop}

/-- What has to be shown about the frames that a call of the contract starts, and nothing else. -/
structure Staged (me : Address) (asked : List Bytes) (At : State → Stage → Prop) (Later : Nat → Stage → Stage → Prop)
    (Meets : State → Frame → Outcome → Stage → Stage → Prop) : Prop where
  refl : ∀ now s, Later now s s
  trans : ∀ {now s t u}, Later now s t → Later now t u → Later now s u
  rests : ∀ {j k s}, At j s → Rests me j k → At k s
  solid : ∀ {j s}, At j s → j.ledger.code me ≠ []
  frame : ∀ {j f a s}, Own me f → Sane j f → (∀ x ∈ hashed j (start j f), x ∈ asked) → run j f = some a → At j s →
    ∃ t, At a.pending t ∧ Later (blockTime j) s t ∧ Meets j f a s t

/-- What holds for a call into the contract, in every stage that it finds. -/
def Conducts (me : Address) (At : State → Stage → Prop) (Later : Nat → Stage → Stage → Prop)
    (Meets : State → Frame → Outcome → Stage → Stage → Prop) : Inspection := fun j f a =>
  Own me f → ∀ s, At j s → ∃ t, At a.pending t ∧ Later (blockTime j) s t ∧ Meets j f a s t

/-- One call and everything below it, also what a reverting caller undoes. -/
structure Abides (me : Address) (At : State → Stage → Prop) (Later : Nat → Stage → Stage → Prop)
    (Meets : State → Frame → Outcome → Stage → Stage → Prop) (j : State) (f : Frame) (a : Outcome) : Prop where
  meets : Conducts me At Later Meets j f a
  nested : Watched (Conducts me At Later Meets) j (start j f) a
  /-- A frame that runs other code for the account says nothing by itself. -/
  moves : Routed me f → ∀ s, At j s → ∃ t, At a.pending t ∧ Later (blockTime j) s t

private def Under (me : Address) (asked : List Bytes) (At : State → Stage → Prop) (Later : Nat → Stage → Stage → Prop)
    (Meets : State → Frame → Outcome → Stage → Stage → Prop) (gas : Nat) : Prop :=
  ∀ {e : State} {c : Frame} {b : Outcome}, c.gas < gas → Sane e c → (∀ x ∈ hashed e (start e c), x ∈ asked) →
    run e c = some b → Abides me At Later Meets e c b

/-- Whatever a frame runs, the calls below it are covered. -/
private theorem any_walk {gas : Nat} (ih : Under me asked At Later Meets gas) (fuel : Nat) (p : Process) (a : Outcome)
    (low : p.env.gas < fuel) (cap : p.env.gas ≤ gas) (fit : Fit p) (known : ∀ x ∈ hashed entry p, x ∈ asked)
    (done : eval entry p = some a) : Watched (Conducts me At Later Meets) entry p a := by
  induction fuel generalizing p with
  | zero => omega
  | succ n loop =>
    cases act : step p with
    | unsupported => rw [eval,drive,act] at done; contradiction
    | halt e left => rw [halt act] at done; cases done; exact .halt act
    | next q =>
      have less := next_lt act
      rw [eval_next act] at done
      exact .next act (loop q (by omega) (by omega) (fit.next act) (fun x hx => known x (hashed_next act less x hx)) done)
    | enter t =>
      have came := entered_step act
      rw [eval_enter came] at done
      cases ran : run t.entry t.child with
      | none => rw [ran] at done; contradiction
      | some b =>
        rw [ran] at done
        have cheap := child_gas came
        have less : (resume t b).env.gas < p.env.gas := decrease came (a := b) (metered ran)
        have kept := ih (Nat.lt_of_lt_of_le cheap cap) (fit.enter act)
          (fun x hx => known x (hashed_child act (run_native ran) cheap x hx)) ran
        exact .enter act ⟨run_native ran,t.child.gas+1,run_eval ran⟩ kept.meets kept.nested
          (loop (resume t b) (by omega) (by omega) (fit.resume act ran)
            (fun x hx => known x (hashed_resume act ran cheap less x hx)) done)

omit H in
/-- The world of a caller that goes on. -/
private theorem rests_back (code : b.pending.ledger.code = p.journal.ledger.code)
    (code' : (resume t b).journal.ledger.code = p.journal.ledger.code) (ok : b.exit.success = true) :
    Rests me b.pending (resume t b).journal :=
  .of_eq (by rw [account_resume,ite_eq_left ok]) (code'.trans code.symm)

private theorem rests_enter (foreign : p.env.owner ≠ me) (act : step p = .enter t) : Rests me p.journal t.entry :=
  ⟨(foreign_enter foreign act).2.2.2,fun _ _ => by rw [child_code act]⟩

private theorem foreign_moves {gas : Nat} (D : Staged me asked At Later Meets) (ih : Under me asked At Later Meets gas)
    {s : Stage} (fuel : Nat) (p : Process) (a : Outcome) (low : p.env.gas < fuel) (cap : p.env.gas ≤ gas) (fit : Fit p)
    (foreign : p.env.owner ≠ me) (first : At entry s) (time : blockTime p.journal = blockTime entry)
    (now : ∃ t, At p.journal t ∧ Later (blockTime entry) s t)
    (known : ∀ x ∈ hashed entry p, x ∈ asked) (done : eval entry p = some a) :
    ∃ t, At a.pending t ∧ Later (blockTime entry) s t := by
  induction fuel generalizing p with
  | zero => omega
  | succ n loop =>
    obtain ⟨u,here,later⟩ := now
    cases act : step p with
    | unsupported => rw [eval,drive,act] at done; contradiction
    | halt e left =>
      rw [halt act] at done
      cases done
      unfold close
      dsimp only
      split
      · exact ⟨u,here,later⟩
      · exact ⟨s,first,D.refl _ _⟩
    | next q =>
      have less := next_lt act
      obtain ⟨same,owner⟩ := foreign_next foreign act
      rw [eval_next act] at done
      exact loop q (by omega) (by omega) (fit.next act) (owner ▸ foreign) ((next_time act).trans time)
        ⟨u,D.rests here (.of_eq same (next_code act)),later⟩ (fun x hx => known x (hashed_next act less x hx)) done
    | enter t =>
      obtain ⟨routed,owner,same,_⟩ := foreign_enter foreign act
      have came := entered_step act
      rw [eval_enter came] at done
      cases ran : run t.entry t.child with
      | none => rw [ran] at done; contradiction
      | some b =>
        rw [ran] at done
        have cheap := child_gas came
        have less : (resume t b).env.gas < p.env.gas := decrease came (a := b) (metered ran)
        have kept := ih (Nat.lt_of_lt_of_le cheap cap) (fit.enter act)
          (fun x hx => known x (hashed_child act (run_native ran) cheap x hx)) ran
        obtain ⟨v,there,more⟩ := kept.moves routed u (D.rests here (rests_enter foreign act))
        rw [(enter_time act).1,time] at more
        have code := (run_code ran).trans (child_code act)
        refine loop (resume t b) (by omega) (by omega) (fit.resume act ran)
          (show t.suspended.env.owner ≠ me from owner ▸ foreign) ((resume_time act (ran_time ran)).trans time) ?_
          (fun x hx => known x (hashed_resume act ran cheap less x hx)) done
        by_cases ok : b.exit.success = true
        · exact ⟨v,D.rests there (rests_back code (resume_code act ran) ok),D.trans later more⟩
        · exact ⟨u,D.rests here (.of_eq (by rw [account_resume,ite_eq_right ok]; exact same) (resume_code act ran)),later⟩

private theorem under (D : Staged me asked At Later Meets) (gas : Nat) : Under me asked At Later Meets gas := by
  induction gas with
  | zero => intro _ _ _ h; omega
  | succ n ih =>
    intro e c b cheap sane known ran
    have cap : (start e c).env.gas ≤ n := Nat.le_of_lt_succ cheap
    have mine : Conducts me At Later Meets e c b := fun own s here => D.frame own sane known ran here
    refine ⟨mine,any_walk ih _ _ _ (Nat.lt_succ_self _) cap sane.start known (run_eval ran),fun routed s here => ?_⟩
    by_cases own : c.owner = me
    · obtain ⟨t,at_,later,_⟩ := mine ⟨own,routed own⟩ s here
      exact ⟨t,at_,later⟩
    · exact foreign_moves D ih _ _ _ (Nat.lt_succ_self _) cap sane.start own here rfl ⟨s,here,D.refl _ _⟩ known (run_eval ran)

/-- Any call in any world, whatever code it runs. -/
theorem Staged.call (D : Staged me asked At Later Meets) (sane : Sane j f)
    (known : ∀ x ∈ hashed j (start j f), x ∈ asked) (ran : run j f = some a) : Abides me At Later Meets j f a :=
  under D (f.gas+1) (Nat.lt_succ_self _) sane known ran

/-- The outer frame of a transaction to another contract, which may create others. -/
theorem Staged.top (D : Staged me asked At Later Meets) {s : Stage} {n : Nat} (fit : Fit p)
    (foreign : p.env.owner ≠ me) (first : At entry s) (time : blockTime p.journal = blockTime entry)
    (now : ∃ t, At p.journal t ∧ Later (blockTime entry) s t)
    (known : ∀ b ∈ (followCreate entry n p).asked H, b ∈ asked) :
    (∀ v ∈ talks n p, ∀ t b, v.result = .called t b → Routed me t.child ∧ Abides me At Later Meets t.entry t.child b ∧
      ∃ u, At t.entry u ∧ Later (blockTime entry) s u) ∧
    ∀ a, LocalCreate.drive entry n p = some a → ∃ t, At a.pending t ∧ Later (blockTime entry) s t := by
  induction n generalizing p with
  | zero => exact ⟨fun _ m => absurd m List.not_mem_nil,nofun⟩
  | succ n ih =>
    have facts := talks_known fit known
    rw [followCreate,Game.asked_bind,moveCreate_eval] at known
    rw [talks] at facts ⊢
    rw [LocalCreate.drive]
    obtain ⟨u,here,later⟩ := now
    cases act : LocalCreate.step p <;> rw [act] at known facts <;> dsimp only at known facts ⊢
    case unsupported => exact ⟨fun _ m => absurd m List.not_mem_nil,nofun⟩
    case halt e left =>
      refine ⟨fun _ m => absurd m List.not_mem_nil,fun a e => ?_⟩
      cases e
      unfold close
      dsimp only
      split
      · exact ⟨u,here,later⟩
      · exact ⟨s,first,D.refl _ _⟩
    case next q =>
      obtain ⟨same,owner⟩ := top_foreign foreign (D.solid here) act
      have ⟨head,rest⟩ := ih (top_fit fit act) (owner ▸ foreign) ((top_time act).trans time)
        ⟨u,D.rests here ⟨⟨0,same⟩,top_code act⟩,later⟩ fun b m => known b (List.mem_append_right _ m)
      refine ⟨?_,rest⟩
      split
      · exact List.forall_mem_cons.mpr ⟨nofun,head⟩
      split
      · exact List.forall_mem_cons.mpr ⟨nofun,head⟩
      · exact head
    case enter t =>
      have go := top_enter act
      obtain ⟨routed,owner,same,_⟩ := foreign_enter foreign go
      rw [Game.asked_bind,runGame_eval] at known
      cases ran : run t.entry t.child <;> rw [ran] at known facts
      · exact ⟨fun _ m => absurd m List.not_mem_nil,nofun⟩
      next b =>
        have ⟨sane,_,mine⟩ := facts _ List.mem_cons_self t b rfl
        have kept := D.call sane mine ran
        have there := D.rests here (rests_enter foreign go)
        obtain ⟨v,after,more⟩ := kept.moves routed u there
        rw [(enter_time go).1,time] at more
        have code := (run_code ran).trans (child_code go)
        have ⟨head,rest⟩ := ih (fit.resume go ran) (show t.suspended.env.owner ≠ me from owner ▸ foreign)
          ((resume_time go (ran_time ran)).trans time) (by
            by_cases ok : b.exit.success = true
            · exact ⟨v,D.rests after (rests_back code (resume_code go ran) ok),D.trans later more⟩
            · exact ⟨u,D.rests here (.of_eq (by rw [account_resume,ite_eq_right ok]; exact same) (resume_code go ran)),later⟩)
          fun b m => known b (List.mem_append_right _ (List.mem_append_right _ m))
        refine ⟨List.forall_mem_cons.mpr ⟨fun w c e => ?_,head⟩,rest⟩
        cases e
        exact ⟨routed,kept,u,there,later⟩

end Hence.Core.Sound

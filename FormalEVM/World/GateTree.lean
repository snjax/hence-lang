import FormalEVM.World.GateFrame
import FormalEVM.World.GateWrites

/-! Nested callbacks of any supported depth while the gate is held.
    A CALL with value can provisionally credit the recipient. Such a
    callback cannot commit the value transfer. Unsupported operations
    return none and are not treated as harmless rollbacks. -/
namespace FormalEVM.World.Execution.Gate
open Calls

/-- Inspection of a concrete child and its outcome, even if an ancestor
    discards the child journal. Incoming value can affect only a frame
    that immediately refuses entry, never a successful observation. -/
structure Guarded (pool : Address) (base : Ledger Accounts) (j : State)
    (f : Frame) (a : Outcome) : Prop where
  before : Frozen pool base j.ledger
  after : Frozen pool base a.pending.ledger
  outside : f.owner ≠ pool →
    j.ledger.balance pool = base.balance pool ∧ a.pending.ledger.balance pool = base.balance pool
  inside : f.owner = pool → f.codeAt = pool ∧ a = refusal j f.gas

variable {pool : Address} {base : Ledger Accounts} {j : State} {p : Process}
  {a : Outcome} {f : Frame} {d : Nat} {check : Inspection} {t : Call}

@[simp] theorem refusal_failed (j : State) (gas : Nat) :
    (refusal j gas).exit.success = false := by unfold refusal; split <;> rfl

@[simp] theorem refusal_entry (j : State) (gas : Nat) :
    (refusal j gas).pending = j := by unfold refusal; split <;> rfl

@[simp] theorem refusal_empty (j : State) (gas : Nat) :
    (refusal j gas).observed = [] := by unfold refusal; split <;> rfl

theorem Guarded.settled (h : Guarded pool base j f a) (success : a.exit.success = true) :
    Intact pool base a.pending.ledger := by
  by_cases atPool : f.owner = pool
  · rw [(h.inside atPool).2,refusal_failed] at success
    contradiction
  exact ⟨h.after,(h.outside atPool).2⟩

theorem Guarded.finish {s : State} (h : Guarded pool base j f a)
    (initial : Intact pool base s.ledger) :
    Intact pool base (a.finish s).ledger := by
  unfold Attempt.finish
  split
  · exact h.settled (by assumption)
  · exact initial

private theorem outsideGuarded (away : f.owner ≠ pool) (initial : Intact pool base j.ledger)
    (last : Intact pool base a.pending.ledger) : Guarded pool base j f a :=
  ⟨initial.toFrozen,last.toFrozen,fun _ => ⟨initial.balance,last.balance⟩,
    fun h => False.elim (away h)⟩

private theorem refused (gate : Installed (base.code pool) d)
    (held : base.state.transient pool 0 ≠ 0) (same : Frozen pool base j.ledger)
    (owner : f.owner = pool) (atCode : f.codeAt = pool) (ran : Executed j f a)
    (tree : Watched check j (start j f) a) :
    Guarded pool base j f a ∧ Watched (Guarded pool base) j (start j f) a := by
  have installed : Installed (j.ledger.code f.codeAt) d := by rw [atCode,same.code]; exact gate
  have busy : locked j f.owner := by rw [locked, owner, same.transient]; exact held
  have deny := ran.eq_of_run (installed.run_locked ran.supported busy)
  subst a
  exact ⟨⟨same,by rw [refusal_entry]; exact same,
    fun neq => False.elim (neq owner),fun _ => ⟨atCode,rfl⟩⟩,noCalls tree (refusal_empty ..)⟩

/-- Frames outside the pool can make arbitrary supported external calls,
    including DELEGATECALL in their own storage context. -/
theorem foreignTree (gate : Installed (base.code pool) d)
    (held : base.state.transient pool 0 ≠ 0) (tree : Watched check j p a)
    (saved : Intact pool base j.ledger) (now : Intact pool base p.journal.ledger)
    (away : p.env.owner ≠ pool) :
    Watched (Guarded pool base) j p a ∧ Intact pool base a.pending.ledger := by
  induction tree with
  | next move _ ih =>
    have next := localStep move
    obtain ⟨rest,last⟩ := ih saved (now.trans (next.foreign _ (Ne.symm away)))
      (next.owner.symm ▸ away)
    exact ⟨.next move rest,last⟩
  | halt stop =>
    refine ⟨.halt stop,?_⟩
    simp only [close]
    split <;> assumption
  | @enter j p t a b move ran _ child _ ih ih' =>
    have call := entered (localEnter move).1
    have visit : Guarded pool base t.entry t.child b ∧
        Watched (Guarded pool base) t.entry (start t.entry t.child) b := by
      by_cases here : t.child.owner = pool
      · exact refused gate held (entry_frozen call now.toFrozen) here
          (route call.dispatch away here) ran child
      have startOK := entry_intact call now away here
      obtain ⟨nested,last⟩ := ih startOK startOK here
      exact ⟨outsideGuarded here startOK last,nested⟩
    have paused : Intact pool base t.suspended.journal.ledger := by rw [call.touch]; exact now
    have resumeOK : Intact pool base (resume t b).journal.ledger := visit.1.finish paused
    have foreignResume : (resume t b).env.owner ≠ pool := by
      change t.suspended.env.owner ≠ pool
      rw [call.owner]; exact away
    obtain ⟨rest,last⟩ := ih' saved resumeOK foreignResume
    exact ⟨.enter move ran visit.1 visit.2 rest,last⟩

/-- Top-level and nested policy. The initial dispatch must not lend the
    pool's storage to foreign code. CALL and STATICCALL always satisfy it. -/
theorem guardedRun (gate : Installed (j.ledger.code pool) d) (busy : locked j pool)
    (dispatch : f.owner = pool → f.codeAt = pool) (ran : run j f = some a) :
    Guarded pool j.ledger j f a ∧ Watched (Guarded pool j.ledger) j (start j f) a := by
  obtain ⟨h,tree,_⟩ := watchRun (protect := Executed) (fun _ h => h) rfl ran
  by_cases here : f.owner = pool
  · exact refused gate busy (Intact.refl ..).toFrozen here (dispatch here) h tree
  obtain ⟨nested,last⟩ := foreignTree gate busy tree (Intact.refl ..) (Intact.refl ..) here
  exact ⟨outsideGuarded here (Intact.refl ..) last,nested⟩

/-- Includes the root of the subtree (which the parent's observation
    records) as well as the visits in the child's observation list. -/
structure Covered (pool : Address) (j : State) (f : Frame) (a : Outcome) : Prop where
  root : Guarded pool j.ledger j f a
  nested : Watched (Guarded pool j.ledger) j (start j f) a

theorem covered (gate : Installed (j.ledger.code pool) d) (busy : locked j pool)
    (dispatch : f.owner = pool → f.codeAt = pool) (ran : run j f = some a) :
    Covered pool j f a := by
  obtain ⟨root,nested⟩ := guardedRun gate busy dispatch ran
  exact ⟨root,nested⟩

/-- The visible result of a reentrant attempt, regardless of the selector,
    value, origin, sender, or whether STATICCALL was used. -/
def Blocked (pool : Address) (o : Observation) : Prop :=
  o.frame.owner = pool → o.frame.codeAt = pool ∧
    o.exit = (if o.frame.gas < 120 then .exception else .reverted []) ∧
    o.gasLeft = o.frame.gas - 120

theorem Guarded.blocked (h : Guarded pool base j f a) (kind : Kind) :
    Blocked pool ⟨kind,f,a.exit,a.gasLeft⟩ := by
  intro owner
  obtain ⟨code,fail⟩ := h.inside owner
  subst a
  refine ⟨code,?_⟩
  change (refusal j f.gas).exit = _ ∧ (refusal j f.gas).gasLeft = f.gas - 120
  unfold refusal
  split
  · exact ⟨rfl, (Nat.sub_eq_zero_of_le (Nat.le_of_lt (by assumption))).symm⟩
  · exact ⟨rfl,rfl⟩

theorem Covered.observations (h : Covered pool j f a) (kind : Kind) :
    ∀ o ∈ (⟨kind,f,a.exit,a.gasLeft⟩ :: a.observed), Blocked pool o := by
  obtain ⟨visits,list,valid⟩ := h.nested.observations
  change a.observed = [] ++ _ at list
  intro o mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact h.root.blocked _
  rw [list,List.nil_append] at mem
  obtain ⟨v,occ,rfl⟩ := List.mem_map.mp mem
  exact (valid v occ).verified.blocked _

theorem Covered.intact (h : Covered pool j f a) : Intact pool j.ledger a.pending.ledger := by
  by_cases here : f.owner = pool
  · rw [(h.root.inside here).2,refusal_entry]
    exact .refl ..
  exact ⟨h.root.after,(h.root.outside here).2⟩

/-- The lock follows the actual storage owner through a real
    CALL or STATICCALL (including a payment). The theorem deliberately
    excludes lending the pool's own storage via foreign DELEGATECALL. -/
theorem externalCall (gate : Installed (p.journal.ledger.code p.env.owner) d)
    (busy : locked p.journal p.env.owner) (call : Entered p t)
    (direct : t.msg.kind ≠ .delegateCall) (ran : run t.entry t.child = some a) :
    Covered p.env.owner t.entry t.child a := by
  have frozen := entry_frozen call (Intact.refl p.env.owner _).toFrozen
  have installed : Installed (t.entry.ledger.code p.env.owner) d := by
    rw [frozen.code]; exact gate
  have held : locked t.entry p.env.owner := by rw [locked,frozen.transient]; exact busy
  apply covered installed held _ ran
  have route := call.dispatch
  cases k : t.msg.kind <;> rw [k] at route direct <;> try contradiction
  · simp only [Frame.child] at route
    split at route <;> try contradiction
    rw [← Option.some.inj route]
    exact id
  · simp only [Frame.child] at route
    rw [← Option.some.inj route]
    exact id

/-- An external child changes the pool's ETH balance only by the payment
    authorized at the call site and only when the payment commits. -/
theorem Covered.resumeLedger (h : Covered p.env.owner t.entry t.child a)
    (call : Entered p t) :
    Intact p.env.owner
      (if a.exit.success then
        p.journal.ledger.transfer p.env.owner t.msg.target t.msg.transfer
      else p.journal.ledger)
      (resume t a).journal.ledger := by
  change Intact _ _ (a.finish t.suspended.journal).ledger
  unfold Attempt.finish
  split
  · have same : t.entry.ledger =
        p.journal.ledger.transfer p.env.owner t.msg.target t.msg.transfer := by
      simp only [Ticket.entry,call.touch,call.owner,Journal.touch]
    rw [← same]
    exact h.intact
  · rw [call.touch]
    exact .refl ..

theorem Covered.stillHeld (h : Covered p.env.owner t.entry t.child a)
    (call : Entered p t) (busy : locked p.journal p.env.owner) :
    locked (resume t a).journal (resume t a).env.owner := by
  have owner : (resume t a).env.owner = p.env.owner := call.owner
  rw [locked,owner]
  change (a.finish t.suspended.journal).ledger.state.transient p.env.owner 0 ≠ 0
  unfold Attempt.finish
  split
  · have frozen := entry_frozen call (Intact.refl p.env.owner _).toFrozen
    rw [h.intact.transient,frozen.transient]
    exact busy
  · rw [call.touch]
    exact busy

end FormalEVM.World.Execution.Gate

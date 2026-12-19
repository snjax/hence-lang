import FormalEVM.World.AbiCall
import FormalEVM.World.StaticExact
import FormalEVM.World.CodeProbe

namespace FormalEVM.World.Execution
open Calls

namespace Gate

/-- The local obligation for a package that permits selected reads while
    locked. A separate ABI certificate constrains which answers are legal. -/
def Screened (c : Bytes) : Prop :=
  ∀ {j : State} {f : Frame} {a : Outcome}, j.ledger.code f.codeAt = c →
    Calls.precompile f.codeAt = false → locked j f.owner → run j f = some a →
    a.pending.ledger = j.ledger ∧ a.observed = [] ∧ (a.exit.success = true → f.value = 0)

theorem Installed.screened {c : Bytes} {d : Nat} (gate : Installed c d) : Screened c := by
  intro j f a code native busy ran
  subst c
  cases Option.some.inj (ran.symm.trans (gate.run_locked native busy))
  simp

variable {pool : Address} {base : Ledger Accounts} {j : State} {p : Process}
  {a : Outcome} {f : Frame} {check : Inspection} {t : Call}

/-- A successful re-entry cannot retain an incoming value payment. A child
    executing on the owner's storage can only enter the installed runtime
    under lock, terminate locally, and leave the entire ledger unchanged.
    Other children have the ordinary frame rule for the owner's accounts. -/
structure ScreenedVisit (pool : Address) (base : Ledger Accounts) (j : State)
    (f : Frame) (a : Outcome) : Prop where
  before : Frozen pool base j.ledger
  after : Frozen pool base a.pending.ledger
  inside : f.owner = pool → f.codeAt = pool ∧ locked j pool ∧ run j f = some a ∧
    a.pending.ledger = j.ledger ∧ a.observed = [] ∧ (a.exit.success = true → f.value = 0)

private theorem enterScreened (gate : Screened (base.code pool))
    (held : base.state.transient pool 0 ≠ 0) (same : Frozen pool base j.ledger)
    (owner : f.owner = pool) (atCode : f.codeAt = pool) (ran : Executed j f a)
    (trace : Watched check j (start j f) a) :
    ScreenedVisit pool base j f a ∧ Watched (ScreenedVisit pool base) j (start j f) a := by
  have code : j.ledger.code f.codeAt = base.code pool := by rw [atCode,same.code]
  have busy : locked j pool := by rw [locked,same.transient]; exact held
  obtain ⟨n,h⟩ := ran.ran
  have actual := Coverage.Probe.completed ran.supported h
  obtain ⟨kept,quiet,zero⟩ := gate code ran.supported (by rw [owner]; exact busy) actual
  exact ⟨⟨same,by rw [kept]; exact same,fun _ => ⟨atCode,busy,actual,kept,quiet,zero⟩⟩,
    noCalls trace quiet⟩

private theorem noPayment (call : Entered p t) (zero : t.child.value = 0) :
    t.msg.transfer = 0 := by
  have h := call.dispatch
  unfold Message.transfer
  cases e : t.msg.kind <;> try rfl
  simp only [e,Frame.child] at h
  split at h <;> try contradiction
  rw [← Option.some.inj h] at zero
  exact zero

/-- Check all children, including failed calls whose journals are later
    discarded. The child entry may already include a provisional ETH
    transfer. Only the resumed frame must preserve the owner's balance. -/
theorem Screened.foreignTree (gate : Screened (base.code pool))
    (held : base.state.transient pool 0 ≠ 0) (tree : Watched check j p a)
    (saved : Intact pool base j.ledger) (now : Intact pool base p.journal.ledger)
    (away : p.env.owner ≠ pool) :
    Watched (ScreenedVisit pool base) j p a ∧ Intact pool base a.pending.ledger := by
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
    have visit : ScreenedVisit pool base t.entry t.child b ∧
        Watched (ScreenedVisit pool base) t.entry (start t.entry t.child) b ∧
        (b.exit.success = true → Intact pool base b.pending.ledger) := by
      by_cases here : t.child.owner = pool
      · obtain ⟨ok,nested⟩ := enterScreened gate held (entry_frozen call now.toFrozen)
          here (route call.dispatch away here) ran child
        refine ⟨ok,nested,fun success => ?_⟩
        obtain ⟨_,_,_,same,_,zero⟩ := ok.inside here
        rw [same]
        simp only [Ticket.entry,noPayment call (zero success),Ledger.transfer,call.touch,
          Journal.touch,true_or,↓reduceIte]
        exact now
      have startOK := entry_intact call now away here
      obtain ⟨nested,last⟩ := ih startOK startOK here
      exact ⟨⟨startOK.toFrozen,last.toFrozen,fun h => False.elim (here h)⟩,nested,fun _ => last⟩
    have resumeOK : Intact pool base (resume t b).journal.ledger := by
      change Intact pool base (b.finish t.suspended.journal).ledger
      unfold Attempt.finish
      split
      · exact visit.2.2 (by assumption)
      · rw [call.touch]; exact now
    have foreignResume : (resume t b).env.owner ≠ pool := by
      change t.suspended.env.owner ≠ pool
      rw [call.owner]; exact away
    obtain ⟨rest,last⟩ := ih' saved resumeOK foreignResume
    exact ⟨.enter move ran visit.1 visit.2.1 rest,last⟩

theorem Screened.tree (gate : Screened (j.ledger.code pool)) (busy : locked j pool)
    (dispatch : f.owner = pool → f.codeAt = pool) (ran : run j f = some a) :
    ScreenedVisit pool j.ledger j f a ∧ Watched (ScreenedVisit pool j.ledger) j (start j f) a ∧
      Intact pool j.ledger a.pending.ledger := by
  obtain ⟨h,tree,_⟩ := watchRun (protect := Executed) (fun _ h => h) rfl ran
  by_cases here : f.owner = pool
  · obtain ⟨ok,nested⟩ := enterScreened gate busy (Intact.refl ..).toFrozen here (dispatch here) h tree
    refine ⟨ok,nested,?_⟩
    rw [(ok.inside here).2.2.2.1]
    exact .refl ..
  obtain ⟨nested,last⟩ := gate.foreignTree busy tree (Intact.refl ..) (Intact.refl ..) here
  exact ⟨⟨(Intact.refl ..).toFrozen,last.toFrozen,fun h => False.elim (here h)⟩,nested,last⟩


/-- A concrete replay witness for every event in the flattened call tree.
    All callback frames start with the same code and storage as the paused
    owner. Their ETH balance may include a provisional payment. -/
def Replayed (pool : Address) (base : Ledger Accounts) (o : Observation) : Prop :=
  o.frame.owner = pool → o.frame.codeAt = pool ∧ ∃ k b,
    Frozen pool base k.ledger ∧ locked k pool ∧ run k o.frame = some b ∧
    b.exit = o.exit ∧ b.gasLeft = o.gasLeft ∧ b.pending.ledger = k.ledger ∧
    b.observed = [] ∧ (b.exit.success = true → o.frame.value = 0)

theorem ScreenedVisit.replayed (h : ScreenedVisit pool base j f a) (kind : Kind) :
    Replayed pool base ⟨kind,f,a.exit,a.gasLeft⟩ := by
  intro owner
  obtain ⟨code,busy,ran,kept,quiet,zero⟩ := h.inside owner
  exact ⟨code,j,a,h.before,busy,ran,rfl,rfl,kept,quiet,zero⟩

theorem Screened.observations (gate : Screened (j.ledger.code pool)) (busy : locked j pool)
    (dispatch : f.owner = pool → f.codeAt = pool) (ran : run j f = some a) (kind : Kind) :
    ∀ o ∈ (⟨kind,f,a.exit,a.gasLeft⟩ :: a.observed), Replayed pool j.ledger o := by
  obtain ⟨root,nested,_⟩ := gate.tree busy dispatch ran
  obtain ⟨visits,list,valid⟩ := nested.observations
  change a.observed = [] ++ _ at list
  intro o mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact root.replayed _
  rw [list,List.nil_append] at mem
  obtain ⟨v,occ,rfl⟩ := List.mem_map.mp mem
  exact (valid v occ).verified.replayed _

end Gate

namespace AbiCall

theorem screened {p : Process} {target : Address} {args : Bytes} {a : Outcome}
    (gate : Gate.Screened (p.journal.ledger.code p.env.owner))
    (busy : Gate.locked p.journal p.env.owner)
    (ran : run (entry p target) (child p target args) = some a) (rest : List Nat) :
    Gate.Intact p.env.owner p.journal.ledger (finish p target args rest a).journal.ledger := by
  have intact := Gate.Screened.tree (j := entry p target) (pool := p.env.owner)
    gate busy (fun h => h) ran
  simp only [finish,Attempt.finish]
  split
  · exact intact.2.2
  · exact .refl ..

end AbiCall

end FormalEVM.World.Execution

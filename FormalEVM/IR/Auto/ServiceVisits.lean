import FormalEVM.IR.Auto.ServiceSlotPolicy
import FormalEVM.IR.Auto.Batch.FrameReplay
import FormalEVM.World.CodeProbe

/-! Validate frame-local input policies against actual nested entries. A
    successful check covers every reached child, including calls after
    earlier siblings and at arbitrary depth. Only the ordinary World step
    relation and the existing FrameReplay interpreter are used. -/
namespace FormalEVM.IR.Auto
open World World.Execution
attribute [local irreducible] run drive step
namespace Batch.FrameReplay

abbrev EntryCheck := State → Frame → Bool

private def accepts (check : EntryCheck) : Nat → Kind × Node → Bool
  | 0, _ => false
  | n+1, (_, .frame j f _ cs _) => check j f && cs.all (accepts check n)

/-- A fixed witness budget is unnecessary. The depth of any successful
    replay is bounded by its own fuel, derived from the entry gas. -/
def validates (check : EntryCheck) (j : State) (f : Frame) :=
  match run j f with
  | some r => r.children.all (accepts check (f.gas+1))
  | none => false

private inductive Inspected (check : EntryCheck) : Process → Prop where
  | halt {p e left} : step p = .halt e left → Inspected check p
  | next {p q} : step p = .next q → Inspected check q → Inspected check p
  | enter {p t a} : step p = .enter t → check t.entry t.child = true →
      Execution.run t.entry t.child = some a → Inspected check (start t.entry t.child) →
      Inspected check (resume t a) → Inspected check p

variable {check : EntryCheck} {p q : Process} {j k : State} {f g : Frame}

private theorem tree {fuel bound : Nat} {cs : List (Kind × Node)} {w : Writes} {r : Run}
    (ran : drive j fuel p cs w = some r)
    (pass : r.children.all (accepts check bound) = true) :
    Inspected check p ∧ cs.all (accepts check bound) = true := by
  induction fuel generalizing j p r bound cs w with
  | zero => contradiction
  | succ n ih =>
    rw [drive] at ran
    simp only [advanceFrame_eq] at ran
    cases move : step p <;> rw [move] at ran
    case unsupported => contradiction
    case halt =>
      cases ran
      exact ⟨.halt move,by simpa [List.all_eq_true] using pass⟩
    case next =>
      obtain ⟨next,old⟩ := ih ran pass
      exact ⟨.next move next,old⟩
    case enter t =>
      dsimp only at ran
      split at ran
      · contradiction
      next ordinary =>
        cases child : drive t.entry n (start t.entry t.child) [] {} with
        | none => simp [child] at ran
        | some a =>
          simp only [child,bind,Option.bind] at ran
          obtain ⟨rest,prev⟩ := ih ran pass
          rw [List.all_cons,Bool.and_eq_true] at prev
          cases bound with
          | zero => exact False.elim (Bool.false_ne_true prev.1)
          | succ b =>
            rw [accepts,Bool.and_eq_true] at prev
            have both := prev.1
            have actual := Coverage.Probe.completed (Bool.eq_false_iff.mpr ordinary)
              (by rw [←drive_result t.entry n (start t.entry t.child) [] {},child]; rfl :
                Execution.drive t.entry n (start t.entry t.child) = some a.result)
            exact ⟨.enter move both.1 actual (ih child both.2).1 rest,prev.2⟩

private theorem Inspected.entered {t : Call} (ok : Inspected check p) (move : step p = .enter t) :
    check t.entry t.child = true ∧ Inspected check (start t.entry t.child) ∧
      ∀ a, Execution.run t.entry t.child = some a → Inspected check (resume t a) := by
  cases ok with
  | halt eq | next eq => simp [move] at eq
  | enter eq pass ran child rest =>
    cases (Action.enter.inj (eq.symm.trans move))
    exact ⟨pass,child,fun a other => (Option.some.inj (ran.symm.trans other)) ▸ rest⟩

private theorem Inspected.reached (ok : Inspected check p) (reached : Coverage.Reached p q) :
    Inspected check q := by
  induction reached with
  | start => exact ok
  | next _ move ih =>
    cases ih with
    | halt eq | enter eq => simp [move] at eq
    | next eq next => exact (Action.next.inj (eq.symm.trans move)) ▸ next
  | returned _ move ran ih => exact (ih.entered move).2.2 _ ran

theorem validates.sound (pass : validates check j f = true) (node : Coverage.Descendant j f k g) :
    (k = j ∧ g = f) ∨ check k g = true := by
  unfold validates run at pass
  split at pass
  · next r ran =>
    split at ran
    · contradiction
    have root := (tree ran pass).1
    suffices ((k = j ∧ g = f) ∨ check k g = true) ∧ Inspected check (start k g) from this.1
    induction node with
    | root => exact ⟨.inl ⟨rfl,rfl⟩,root⟩
    | enter _ path move ih =>
      have found := (ih.2.reached path).entered move
      exact ⟨.inr found.1,found.2.1⟩
  · contradiction

end Batch.FrameReplay
namespace ServiceReplay.ServiceRoots
open Batch.FrameReplay Proof

/-- The journal already verifies payment and execution. Check which root was
    called and its domain at the actual credited entry, even on rollback. -/
def checkRoots (roots : List Bundle.Item) (admit : EntryCheck) (qs : List RecordedCall) : Bool :=
  let sites := Bundle.sites roots
  qs.all fun q => sites.contains q.frame.owner && q.frame.codeAt == q.frame.owner &&
    admit q.entry q.frame

/-- A completed run covers all reached frames, including discarded children.
    Precompiles cannot have a successful run in this execution model. -/
theorem ordinaryOfRun {j : State} {f : Frame} {o : Outcome}
    (ran : Execution.run j f = some o) : Coverage.Ordinary j f := by
  intro k g node
  obtain ⟨_,child⟩ := node.receipt ran
  exact (watchRun (protect := Executed) (fun _ h => h) rfl child).1.supported

theorem checkRoots.sound {roots qs} {admit : EntryCheck} {allowed : Domain}
    {j k : State} {inputs : List Request}
    (domain : ∀ {k f}, admit k f = true → allowed k f)
    (played : driveJournal j inputs = some (qs,k))
    (pass : checkRoots roots admit qs = true) :
    Admits roots allowed Coverage.Ordinary j inputs := by
  induction inputs generalizing j qs with
  | nil => trivial
  | cons i rest ih =>
    simp only [driveJournal,bind,Option.bind,pure,Pure.pure] at played
    split at played
    · contradiction
    next funded =>
      split at played
      · contradiction
      next o ran =>
        dsimp only at played
        split at played
        · contradiction
        next result tail =>
          obtain ⟨_,_⟩ := result
          cases played
          simp only [checkRoots,List.all_cons,Bool.and_eq_true,List.contains_iff_mem,
            beq_iff_eq,Request.record] at pass
          obtain ⟨⟨⟨member,target⟩,fit⟩,more⟩ := pass
          refine ⟨Classical.byContradiction funded,member,target,domain fit,ordinaryOfRun ran,?_⟩
          intro a eq
          cases Option.some.inj (ran.symm.trans eq)
          exact ih tail more

/-- A discarded parent, failed visit, or static entry needs no input proof.
    Only check the successful writable visits using the supplied ABI rule. -/
def visits (owner : Address) (permits : Frame → Bool) (q : RecordedCall) : List Frame :=
  if q.frame.owner == owner || !q.keep || !q.receipt.exit.success then [] else
    q.receipt.observed.filterMap fun obs =>
      if obs.frame.owner == owner && obs.exit.success && !obs.frame.readOnly && permits obs.frame
      then some obs.frame else none

/-- Includes directly invoked roots even after failure. Can serve as the
    input footprint for a finite scope checker such as Market.scopeOf. -/
def inputFrames (owner : Address) (permits : Frame → Bool) (qs : List RecordedCall) :=
  qs.flatMap fun q => if q.frame.owner == owner then [q.frame] else visits owner permits q

/-- No additional replay on the quiet or static path. Repeated equal frames
    are checked at every actual entry, since their balances may differ. -/
def checkChildren (owner : Address) (permits : Frame → Bool) (admit : EntryCheck)
    (qs : List RecordedCall) : Bool :=
  qs.all fun q =>
    let fs := visits owner permits q
    fs.isEmpty || validates (fun k f => !fs.contains f || admit k f) q.entry q.frame

theorem checkChildren.sound {owner permits qs} {admit : EntryCheck} {allowed : Domain}
    (domain : ∀ {k f}, admit k f = true → allowed k f)
    (pass : checkChildren owner permits admit qs = true) :
    ChildInputs owner allowed permits qs := by
  rintro q mem other keep ok k f here _ ro yes ⟨obs,seen,eq,good⟩ node _
  have inside : f ∈ visits owner permits q := by
    unfold visits
    rw [ite_eq_right (by simp [other,keep,ok])]
    exact List.mem_filterMap.mpr ⟨obs,seen,by simp [eq,here,good,ro,yes]⟩
  have checked := Bool.or_eq_true_iff.mp (List.all_eq_true.mp pass q mem)
  rcases checked with empty | replay
  · simp [List.isEmpty_iff.mp empty] at inside
  rcases validates.sound replay node with ⟨_,eq⟩ | admitted
  · exact False.elim (other (eq ▸ here))
  exact domain (by simpa [inside] using admitted)

end ServiceReplay.ServiceRoots
end FormalEVM.IR.Auto

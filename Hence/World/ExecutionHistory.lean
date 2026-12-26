import Hence.World.ExecutionPath
import Hence.World.Series

namespace Hence.World.Execution
open Calls
set_option maxRecDepth 12000
set_option maxHeartbeats 600000

variable [H : EVM.Hash]

section
variable {p q : Process} {f : Frame} {j : State} {a b : Outcome}

private def Preserves (p : Process) : Action → Prop
  | .next q => q.journal.ledger.code = p.journal.ledger.code ∧
      q.env.codeAt = p.env.codeAt ∧ q.observations = p.observations
  | .enter t => beginCall p = .entered t
  | _ => True

private def PreservesCall (p : Process) : Begin Accounts Observation → Prop
  | .refused q => Preserves p (.next q)
  | .entered t => t.suspended.env.codeAt = p.env.codeAt
  | _ => True

omit H in
private theorem preserved_call (p : Process) : PreservesCall p (dial p) := by
  unfold dial
  dsimp only
  split <;> try exact True.intro
  simp only [invoke]
  split <;> try exact True.intro
  split <;> try exact True.intro
  split
  · exact ⟨rfl, rfl, List.append_nil _⟩
  · rfl

omit H in
private theorem preserved_refusal (h : beginCall p = .refused q) : Preserves p (.next q) := by
  have same := preserved_call p
  rw [begin_refused h] at same
  exact same

omit H in
private theorem preserved_answer {t : Call} {a : Outcome} (h : beginCall p = .answered t a) :
    Preserves p (.next (finishCall t a)) := by
  have it := answered h
  refine ⟨by rw [it.journal]; rfl,?_,?_⟩
  · have same := preserved_call p
    rw [it.dials] at same
    exact same
  · change t.suspended.observations ++ a.observed = _
    rw [it.silent,List.append_nil,(dialled it.dials).history]

omit H in
private theorem preserved_advance (p : Process) (cost guard : Nat) (cpu : EVM.Frame)
    (s : State) (same : s.ledger.code = p.journal.ledger.code) :
    Preserves p (advance p cost guard cpu s) := by
  unfold advance
  split
  · trivial
  exact ⟨same,rfl,rfl⟩

omit H in
private theorem preserved_copy (p : Process) (data : Bytes) (to offset size : Nat) (stack : List Nat) {mem : Bool} :
    Preserves p (copy p data to offset size stack mem) := by
  unfold copy
  dsimp only
  split
  · trivial
  exact preserved_advance _ _ _ _ _ rfl

omit H in
private theorem preserved_extra (p : Process) : Preserves p (extra p) := by
  unfold extra
  dsimp only
  split <;> first | exact preserved_advance _ _ _ _ _ rfl | exact preserved_copy .. | exact True.intro | skip
  all_goals split <;> first | exact preserved_advance _ _ _ _ _ rfl | exact preserved_copy .. | exact True.intro | exact (by assumption : beginCall p = .entered _) | exact preserved_refusal (by assumption) | exact preserved_answer (by assumption)

private theorem preserved (p : Process) : Preserves p (step p) := by
  unfold step
  split
  · exact preserved_advance _ _ _ _ _ rfl
  · split <;> exact True.intro
  · exact True.intro
  · exact preserved_extra _

private theorem preserved_next (move : step p = .next q) : Preserves p (.next q) := by
  have same := preserved p
  rw [move] at same
  exact same

theorem next_code (move : step p = .next q) :
    q.journal.ledger.code = p.journal.ledger.code := (preserved_next move).1

theorem next_image (move : step p = .next q) : image q = image p := by
  unfold image
  rw [next_code move, (preserved_next move).2.1]

theorem entered_step {t : Call} (move : step p = .enter t) : beginCall p = .entered t := by
  have same := preserved p
  rw [move] at same
  exact same

theorem child_code {t : Call} (move : step p = .enter t) :
    t.entry.ledger.code = p.journal.ledger.code := by
  unfold Ticket.entry Ledger.transfer
  rw [(entered (entered_step move)).touch]
  dsimp only
  split <;> rfl

private theorem finish_code {t : Call} {images : Address → Bytes} (move : step p = .enter t)
    (now : p.journal.ledger.code = images) (result : a.pending.ledger.code = images) :
    (resume t a).journal.ledger.code = images := by
  change (a.finish t.suspended.journal).ledger.code = images
  unfold Attempt.finish
  split
  · exact result
  · rw [(entered (entered_step move)).touch]
    exact now

/-- A nested drive uses its parent's remaining recursion depth. When a
    standalone result is known, a different successful fuel bound cannot
    change that result. Neither definition assumes the call succeeded. -/
structure Executed (j : State) (f : Frame) (a : Outcome) : Prop where
  supported : precompile f.codeAt = false
  ran : ∃ fuel, drive j fuel (start j f) = some a

theorem Executed.eq_of_run (h : Executed j f a) (ran : run j f = some b) : a = b := by
  rw [run,h.supported] at ran
  obtain ⟨fuel,actual⟩ := h.ran
  exact Option.some.inj ((drive_more actual (Nat.le_max_left fuel (f.gas+1))).symm.trans
    (drive_more (n := f.gas+1) ran (Nat.le_max_right fuel _)))

end

abbrev Inspection := State → Frame → Outcome → Prop

/-- A proof tree following every opcode and every entered child. Both
    premises of 'enter' are required even if the parent later reverts.
    The policy sees the real child-entry journal before any child writes. -/
inductive Watched (protect : Inspection) : State → Process → Outcome → Prop
  | next {j p q a} (move : step p = .next q)
      (rest : Watched protect j q a) : Watched protect j p a
  | halt {j p e left} (stop : step p = .halt e left) :
      Watched protect j p (close j p e left)
  | enter {j p t a b} (move : step p = .enter t)
      (ran : Executed t.entry t.child b) (ok : protect t.entry t.child b)
      (child : Watched protect t.entry (start t.entry t.child) b)
      (rest : Watched protect j (resume t b) a) : Watched protect j p a

variable {p : Process} {j : State} {f : Frame} {a : Outcome} {protect : Inspection}
  {images : Address → Bytes}

private theorem watchDrive (sound : ∀ {j : State} {f a}, j.ledger.code = images →
    Executed j f a → protect j f a)
    {fuel : Nat} (h : drive j fuel p = some a)
    (installed : j.ledger.code = images) (now : p.journal.ledger.code = images) :
    Watched protect j p a ∧ a.pending.ledger.code = images := by
  induction fuel generalizing j p a with
  | zero => contradiction
  | succ fuel ih =>
    rw [drive] at h
    cases act : step p with
    | unsupported => rw [act] at h; contradiction
    | halt e left =>
      rw [act] at h
      cases h
      refine ⟨.halt act,?_⟩
      unfold close
      dsimp only
      split <;> assumption
    | next q =>
      rw [act] at h
      obtain ⟨proof,final⟩ := ih h installed ((next_code act).trans now)
      exact ⟨.next act proof,final⟩
    | enter t =>
      rw [act] at h
      dsimp only at h
      split at h
      · contradiction
      next native =>
        cases child : drive t.entry fuel (start t.entry t.child) with
        | none => rw [child] at h; contradiction
        | some b =>
          rw [child] at h
          have atEntry := (child_code act).trans now
          have ran : Executed t.entry t.child b := ⟨Bool.eq_false_iff.mpr native,_,child⟩
          obtain ⟨tree,result⟩ := ih child atEntry atEntry
          have after := finish_code act now result
          obtain ⟨rest,final⟩ := ih (p := resume t b) h installed after
          exact ⟨.enter act ran (sound atEntry ran) tree rest,final⟩

theorem watchRun (sound : ∀ {j : State} {f a}, j.ledger.code = images →
    Executed j f a → protect j f a) (installed : j.ledger.code = images)
    (h : run j f = some a) :
    protect j f a ∧ Watched protect j (start j f) a ∧ a.pending.ledger.code = images := by
  unfold run at h
  split at h
  · contradiction
  next native =>
    exact ⟨sound installed ⟨Bool.eq_false_iff.mpr native,_,h⟩,watchDrive sound h installed installed⟩

/-- Both a committed child and a rolled-back child preserve the code map. -/
theorem resume_code {t : Call} {a : Outcome} (move : step p = .enter t) (ran : run t.entry t.child = some a) :
    (resume t a).journal.ledger.code = p.journal.ledger.code := by
  exact finish_code move rfl
    (watchRun (protect := fun _ _ _ => True) (by intros; trivial) (child_code move) ran).2.2

/-- Delegation can make the executing address differ from the owner. Resume
    restores the parent's code address independently of this choice. -/
theorem resume_image {t : Call} {a : Outcome} (move : step p = .enter t) (ran : run t.entry t.child = some a) :
    image (resume t a) = image p := by
  have same := preserved_call p
  rw [(begin_entered (entered_step move)).1] at same
  unfold image
  rw [resume_code move ran]
  exact congrArg p.journal.ledger.code same

/-- An observation enriched with the concrete parent machine state at the
    CALL-family opcode, the ticket and the full child outcome. -/
structure Visit where
  parent : Process
  ticket : Call
  result : Outcome

def Visit.observation (v : Visit) : Observation :=
  ⟨v.ticket.msg.kind,v.ticket.child,v.result.exit,v.result.gasLeft⟩

structure Visit.Checked (protect : Inspection) (v : Visit) : Prop where
  dispatch : Entered v.parent v.ticket
  executed : Executed v.ticket.entry v.ticket.child v.result
  verified : protect v.ticket.entry v.ticket.child v.result
  subtree : Watched protect v.ticket.entry (start v.ticket.entry v.ticket.child) v.result

/-- Preserve the entire preorder list, including duplicates and reverted
    subtrees. The flattened receipt alone lacks the journal at each CALL. -/
theorem Watched.observations (tree : Watched protect j p a) :
    ∃ visits : List Visit, a.observed = p.observations ++ visits.map Visit.observation ∧
      ∀ v ∈ visits, Visit.Checked protect v := by
  induction tree with
  | @next j p q a move _ ih =>
    rw [← (preserved_next move).2.2]
    exact ih
  | halt => exact ⟨[],(List.append_nil _).symm,by simp⟩
  | @enter j p t a b move ran ok child rest ih ih' =>
    have routed := entered (entered_step move)
    obtain ⟨inside,first,cert⟩ := ih
    obtain ⟨tail,last,checked⟩ := ih'
    let current : Visit := ⟨p,t,b⟩
    refine ⟨current :: (inside ++ tail),?_,?_⟩
    · change b.observed = [] ++ _ at first
      change a.observed = (t.suspended.observations ++ (current.observation :: b.observed)) ++ _ at last
      simp only [last,first,routed.history,List.nil_append,List.append_assoc,List.cons_append,
        List.map_cons,List.map_append]
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | mem
      · exact ⟨routed,ran,ok,child⟩
      exact (List.mem_append.mp mem).elim (cert v) (checked v)

inductive WatchedSeries (protect : Inspection) :
    List Invocation → State → List Outcome → State → Prop
  | nil {j : State} : WatchedSeries protect [] j [] j
  | cons {i : Invocation} {rest : List Invocation} {j : State} {a : Outcome} {receipts : List Outcome} {final : State}
      (ran : run (i.enter j) i.frame = some a) (verified : protect (i.enter j) i.frame a)
      (nested : Watched protect (i.enter j) (start (i.enter j) i.frame) a)
      (tail : WatchedSeries protect rest a.pending receipts final) :
      WatchedSeries protect (i :: rest) j (a :: receipts) final

variable {calls : List Invocation} {receipts : List Outcome} {final : State}

theorem watchSeries (sound : ∀ {j : State} {f a}, j.ledger.code = images →
    Executed j f a → protect j f a) (installed : j.ledger.code = images)
    (h : series calls j = some (receipts,final)) :
    WatchedSeries protect calls j receipts final := by
  induction calls generalizing j receipts with
  | nil =>
    rw [series] at h
    cases h
    exact .nil
  | cons i rest ih =>
    rw [series] at h
    cases ran : run (i.enter j) i.frame with
    | none => rw [ran] at h; contradiction
    | some a =>
      simp only [ran, bind, Option.bind] at h
      have initial : (i.enter j).ledger.code = images := by
        unfold Invocation.enter
        split <;> exact installed
      obtain ⟨ok,tree,same⟩ := watchRun sound initial ran
      cases r : series rest a.pending with
      | none => rw [r] at h; contradiction
      | some pair =>
        obtain ⟨out,last⟩ := pair
        rw [r] at h
        cases h
        exact .cons ran ok tree (ih same r)

theorem WatchedSeries.receipt (history : WatchedSeries protect calls j receipts final)
    (mem : a ∈ receipts) :
    ∃ entry f, run entry f = some a ∧ protect entry f a ∧
      ∃ visits : List Visit, a.observed = visits.map Visit.observation ∧
        ∀ v ∈ visits, Visit.Checked protect v := by
  induction history with
  | nil => contradiction
  | cons ran verified nested _ ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨_,_,ran,verified,nested.observations⟩
    exact ih tail

end Hence.World.Execution

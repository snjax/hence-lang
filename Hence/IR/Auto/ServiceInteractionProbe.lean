import Hence.IR.Auto.ServicePaymentResult
import Hence.IR.Auto.ServiceReadResult
import Hence.World.CodeProbe
import Hence.World.CodeObservations

/-! Locate a rejected CALL or STATICCALL on the running machine without
    reading the exit or journal of its parent. Only the current frame's
    instructions are searched. The stored receipt still includes nested
    calls, so the proof rules out confusing a caught failure in a token
    (including one in delegated code) with a failed request by the pool. -/
namespace Hence.IR.Auto.ServiceInteractionProbe
open ServicePaymentResult
open World World.Execution
attribute [local irreducible] step run eval
set_option maxHeartbeats 500000

def failed (types : List DSL.Signature) (pool : Address) (o : Observation) : Bool :=
  match o.kind with
  | .call _ => o.frame.sender == pool && !accepted o.frame.data o.exit
  | .staticCall => o.frame.sender == pool && !ServiceReadResult.accepts types o.frame.data o.exit
  | .delegateCall => false

def localTail : Nat → Process → Bool
  | 0,_ => false
  | n+1,p => match step p with
    | .next q => localTail n q
    | .halt .. => true
    | _ => false

/-- A snapshot rule may only know how to validate the first direct child.
    Subsequent observations could belong to recursive calls on the same
    owner with the same calldata. Never scan the flattened list for them. -/
def find (types : List DSL.Signature) (firstOnly : Bool) (pool : Address) : Nat → Process → Option Observation
  | 0,_ => none
  | n+1,p => match step p with
    | .next q => find types firstOnly pool n q
    | .enter t =>
      if Calls.precompile t.child.codeAt then none
      else match drive t.entry n (start t.entry t.child) with
        | none => none
        | some a =>
          let o : Observation := ⟨t.msg.kind,t.child,a.exit,a.gasLeft⟩
          if failed types pool o then
            if localTail n (resume t a) then some o else none
          else if firstOnly then none else find types firstOnly pool n (resume t a)
    | _ => none

def probe (types : List DSL.Signature) (firstOnly : Bool) (fuel : Nat) (j : State) (f : Frame) :=
  find types firstOnly f.owner fuel (start j f)

variable {types : List DSL.Signature} {n : Nat} {j : State} {p : Process} {f : Frame} {a : Outcome}
  {pool : Address} {v : Observation} {firstOnly : Bool}

/-- Require a supported local continuation. Halt status, final gas,
    storage and logs do not enter this test. -/
private theorem tailRun (done : localTail n p = true) (entry : State) :
    ∃ out, eval entry p = some out ∧ out.observed = p.observations := by
  induction n generalizing p with
  | zero => contradiction
  | succ n ih =>
    rw [localTail] at done
    cases move : step p <;> rw [move] at done
    case halt => exact ⟨_,halt move entry,rfl⟩
    case next =>
      rw [eval_next move, ← historyNext move]
      exact ih done
    all_goals contradiction

theorem find_sound (found : find types firstOnly pool n p = some v) (entry : State) :
    ∃ out, eval entry p = some out ∧ v ∈ out.observed ∧ failed types pool v = true ∧
      (firstOnly = true → p.observations = [] → out.observed.head? = some v) := by
  induction n generalizing p with
  | zero => contradiction
  | succ n ih =>
    rw [find] at found
    cases move : step p <;> rw [move] at found
    case next => rw [eval_next move, ← historyNext move]; exact ih found
    case enter t =>
      dsimp only at found
      split at found
      · contradiction
      next ordinary =>
        split at found
        · contradiction
        next child done =>
          rw [eval_enter (entered_step move),Coverage.Probe.completed
            (Bool.eq_false_iff.mpr ordinary) done,Option.bind_some]
          split at found
          next bad =>
            split at found
            next localOnly =>
              cases found
              obtain ⟨out,ran,observed⟩ := tailRun localOnly entry
              refine ⟨out,ran,?_,bad,?_⟩
              · rw [observed]
                exact List.mem_append_right _ List.mem_cons_self
              intro _ empty
              rw [observed]
              simp [resume, Calls.finishCall, (Calls.entered (entered_step move)).history, empty]
            contradiction
          split at found
          · contradiction
          next later =>
            obtain ⟨out,ran,seen,bad,_⟩ := ih found
            exact ⟨out,ran,seen,bad,fun h => (later h).elim⟩
    all_goals contradiction

theorem probe_sound (native : Calls.precompile f.codeAt = false) (found : probe types firstOnly n j f = some v) :
    ∃ out, run j f = some out ∧ v ∈ out.observed ∧ failed types f.owner v = true ∧
      (firstOnly = true → out.observed.head? = some v) := by
  obtain ⟨out,ran,seen,bad,head⟩ := find_sound found j
  exact ⟨out,run_of_path native (.refl _) ran,seen,bad,fun h => head h rfl⟩

/-- Unbounded interface for symbolic callers. Supply a reached parent
    instruction and the failed child, or let the executable probe certify
    the whole premise. Neither alternative assumes a parent receipt. -/
def Rejected (types : List DSL.Signature) (firstOnly : Bool) (j : State) (f : Frame) (v : Observation) : Prop :=
  (∃ fuel, probe types firstOnly fuel j f = some v) ∨
    (Coverage.Children j f ∧ ∃ p t b, Coverage.Reached (start j f) p ∧ step p = .enter t ∧
      run t.entry t.child = some b ∧ v = ⟨t.msg.kind,t.child,b.exit,b.gasLeft⟩ ∧ failed types f.owner v = true ∧
      (firstOnly = true → p.observations = []))

theorem Rejected.sound {body} (rejected : Rejected types firstOnly j f v)
    (cert : Coverage.accepts body = true) (image : j.ledger.code f.codeAt = body)
    (native : Calls.precompile f.codeAt = false) :
    ∃ out, run j f = some out ∧ v ∈ out.observed ∧ failed types f.owner v = true ∧
      (firstOnly = true → out.observed.head? = some v) := by
  rcases rejected with ⟨_,found⟩ | ⟨children,p,t,b,path,move,child,rfl,bad,head⟩
  · exact probe_sound native found
  obtain ⟨out,ran⟩ := Coverage.run_total cert image native children
  obtain ⟨_,tree,_⟩ := watchRun (protect := Executed) (fun _ h => h) rfl ran
  cases path.suffix tree with
  | next op | halt op => rw [move] at op; contradiction
  | enter op executed _ _ tail =>
    rw [move] at op
    cases op
    cases executed.eq_of_run child
    obtain ⟨_,seen,_⟩ := tail.observations
    refine ⟨out,ran,?_,bad,?_⟩ <;> rw [seen]
    · exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
    intro h
    simp [resume, Calls.finishCall, (Calls.entered (entered_step move)).history,head h]

def Clear (types : List DSL.Signature) (pool : Address) (obs : List Observation) : Prop :=
  ∀ o ∈ obs, failed types pool o = false

theorem Clear.append {xs ys} (left : Clear types pool xs) (right : Clear types pool ys) :
    Clear types pool (xs ++ ys) :=
  fun o mem => (List.mem_append.mp mem).elim (left o) (right o)

theorem Clear.cons {xs} (head : failed types pool v = false) (tail : Clear types pool xs) :
    Clear types pool (v :: xs) := by
  intro o mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact head
  exact tail o mem

private theorem foreign {base} (tree : Watched (Gate.Guarded pool base) j p a)
    (away : p.env.owner ≠ pool) (before : Clear types pool p.observations) :
    Clear types pool a.observed := by
  induction tree with
  | halt => exact before
  | next move _ ih =>
    exact ih ((Gate.localStep move).owner.symm ▸ away) (by rw [historyNext move]; exact before)
  | @enter j p t a b move _ child _ _ ih ih' =>
    have call := Calls.entered (entered_step move)
    apply ih'
    · change t.suspended.env.owner ≠ pool
      rw [call.owner]
      exact away
    apply Clear.append
    · rw [call.history]
      exact before
    apply Clear.cons
    · have dispatch := call.dispatch
      cases kind : t.msg.kind
      case call =>
        rw [kind,Frame.child] at dispatch
        split at dispatch
        · contradiction
        simp [failed, ← Option.some.inj dispatch, away]
      case staticCall =>
        rw [kind,Frame.child] at dispatch
        simp [failed, ← Option.some.inj dispatch, away]
      rfl
    by_cases here : t.child.owner = pool
    · rw [(child.inside here).2, Gate.refusal_empty]
      simp [Clear]
    exact ih here (by simp [start,Clear])

private theorem nested (guarded : Gate.Covered pool j f a) : Clear types pool a.observed := by
  by_cases here : f.owner = pool
  · rw [(guarded.root.inside here).2, Gate.refusal_empty]
    simp [Clear]
  exact foreign guarded.nested here (by simp [start,Clear])

private theorem reads_clear {rs tr obs}
    (read : ServiceRouteSource.Reads pool rs tr obs)
    (ack : tr.all (ServiceReadResult.acknowledged types) = true) : Clear types pool obs := by
  induction read with
  | nil => simp [Clear]
  | cons _ covered matched _ ih =>
    obtain ⟨head,rest⟩ := Bool.and_eq_true_iff.mp ack
    apply Clear.append _ (ih rest)
    apply Clear.cons _ (nested covered)
    simp [failed, ServiceReadResult.accepted head matched]

theorem receipts {reads trace base rs tr obs logs}
    (read : ServiceRouteSource.Reads pool reads trace base)
    (ack : trace.all (ServiceReadResult.acknowledged types) = true)
    (paid : Payments pool base rs tr obs logs) : Clear types pool obs := by
  induction paid with
  | nil => exact reads_clear read ack
  | paid _ _ _ _ _ covered _ _ ack ih =>
    apply ih.append
    apply Clear.cons _ (nested covered)
    simp [failed, ack]

end Hence.IR.Auto.ServiceInteractionProbe

import FormalEVM.IR.Auto.Batch.LeafBudget

/-! Reproduce a parent's exceptional halt after an arbitrary number of
    calls selected by a receipt policy. No child answer or gas charge is supplied
    to the machine. Only retry the instruction that actually stopped. -/
namespace FormalEVM.IR.Auto.Batch.QueryBudget
open World World.Execution

/-- The parent's path includes each suspended call and the actual returned
    machine outcome at the original budget. -/
inductive Prefix : Nat → Process → Process → Prop
  | stop {n} (p) : Prefix (n+1) p p
  | more {p q last n} : step p = .next q → Prefix n q last → Prefix (n+1) p last
  | query {p t fuel r last} : step p = .enter t → Calls.precompile t.child.codeAt = false →
      FrameReplay.drive t.entry fuel (start t.entry t.child) [] {} = some r →
      Prefix fuel (resume t r.result) last → Prefix (fuel+1) p last

def Exhausted (fuel : Nat) (p : Process) : Prop :=
  ∃ last, Prefix fuel p last ∧ step last = .halt .exception 0 ∧
    ∃ n : Nat, 0 < n ∧ LeafBudget.progress (step (LeafBudget.topUp last n)) = true

/-- Compare the actual effects of a leaf, even when the parent later
    discards them. The nodes originate in FrameReplay.run. -/
private def sameLeaf (t : Call) (r : FrameReplay.Run) : Kind × FrameReplay.Node → Bool
  | (kind, .frame j f o [] w) =>
    let pre := t.entry.ledger.state
    let post := r.result.pending.ledger.state
    let a := j.ledger.state
    let b := o.pending.ledger.state
    kind == t.msg.kind && f == t.child && o.exit == r.result.exit && o.gasLeft == r.result.gasLeft &&
    o.observed.isEmpty && r.children.isEmpty && r.result.observed.isEmpty &&
    w.persistent == r.writes.persistent && w.transient == r.writes.transient &&
    pre.logs == a.logs && post.logs == b.logs && pre.refund == a.refund && post.refund == b.refund &&
    w.persistent.all (fun k => pre.current f.owner k == a.current f.owner k &&
                              post.current f.owner k == b.current f.owner k) &&
    w.transient.all (fun k => pre.transient f.owner k == a.transient f.owner k &&
                             post.transient f.owner k == b.transient f.owner k) &&
    (r.result.exit != .exception || LeafBudget.check t.entry t.child w)
  | _ => false

private def allowed (kind : Kind) := kind == .staticCall || kind == .call 0

/-- Reconstruct every child using the original fuel. Also pin its
    calldata, return data, gas and ordering against the outer receipt. -/
private def scan (supported : Kind → Bool)
    (accept : Call → FrameReplay.Run → Kind × FrameReplay.Node → Bool) (target : FrameReplay.Writes) :
    Nat → Process → FrameReplay.Writes → List (Kind × FrameReplay.Node) → Bool
  | 0, _, _, _ => false
  | fuel+1, p, w, rest =>
    let a := FrameReplay.advanceFrame p w
    match a.1 with
    | .next q => scan supported accept target fuel q a.2 rest
    | .enter t => Id.run do
      if Calls.precompile t.child.codeAt || !supported t.msg.kind then return false
      let some r := FrameReplay.drive t.entry fuel (start t.entry t.child) [] {} | return false
      let h :: tail := rest | return false
      if !accept t r h then return false
      return scan supported accept target fuel (resume t r.result) w tail
    | .halt .exception 0 =>
      rest.isEmpty && w.persistent == target.persistent && w.transient == target.transient &&
        LeafBudget.progress (step (LeafBudget.topUp p 65536))
    | _ => false

def checkWith (supported : Kind → Bool)
    (accept : Call → FrameReplay.Run → Kind × FrameReplay.Node → Bool) (j : State) (f : Frame) (w : FrameReplay.Writes) (os : List (Kind × FrameReplay.Node)) :=
  !Calls.precompile f.codeAt && !os.isEmpty && scan supported accept w (f.gas+1) (start j f) {} os

private theorem sound (supported : Kind → Bool)
    (accept : Call → FrameReplay.Run → Kind × FrameReplay.Node → Bool) (w : FrameReplay.Writes) (n : Nat) (p : Process)
    (done : FrameReplay.Writes) (os : List (Kind × FrameReplay.Node))
    (h : scan supported accept w n p done os = true) : Exhausted n p := by
  induction n generalizing p done os with
  | zero => contradiction
  | succ fuel ih =>
    rw [scan] at h
    simp only [FrameReplay.advanceFrame_eq] at h
    cases a : step p <;> rw [a] at h <;> try contradiction
    case next q =>
      obtain ⟨last,pre,why⟩ := ih q _ _ h
      exact ⟨last,.more a pre,why⟩
    case halt e left =>
      cases e <;> cases left <;> try contradiction
      exact ⟨p,.stop _,a,65536,by decide,(Bool.and_eq_true_iff.mp h).2⟩
    case enter t =>
      simp only [Id.run,pure] at h
      split at h
      · contradiction
      next safe =>
        simp only [Bool.or_eq_true,not_or] at safe
        split at h <;> try contradiction
        next r ran =>
          split at h <;> try contradiction
          split at h <;> try contradiction
          obtain ⟨last,pre,why⟩ := ih (resume t r.result) done _ h
          exact ⟨last,.query a (by simpa using safe.1) ran pre,why⟩

theorem checkWith_sound {supported : Kind → Bool}
    {accept : Call → FrameReplay.Run → Kind × FrameReplay.Node → Bool}
    {j : State} {f : Frame} {w : FrameReplay.Writes} {os : List (Kind × FrameReplay.Node)}
    (h : checkWith supported accept j f w os = true) : Exhausted (f.gas+1) (start j f) :=
  sound supported accept w _ _ _ _ (Bool.and_eq_true_iff.mp h).2

def check := checkWith allowed sameLeaf

theorem check_sound {j : State} {f : Frame} {w : FrameReplay.Writes} {os : List (Kind × FrameReplay.Node)}
    (h : check j f w os = true) : Exhausted (f.gas+1) (start j f) :=
  checkWith_sound h

def restored (j k : State) (addr : Address) (w : FrameReplay.Writes) : Bool :=
  let pre := j.ledger.state
  let post := k.ledger.state
  j.ledger.balance addr == k.ledger.balance addr &&
    w.persistent.all (fun i => pre.current addr i == post.current addr i) &&
    w.transient.all (fun i => pre.transient addr i == post.transient addr i)

/-- The same touched key may appear in multiple calls. Compare every one
    against the opening of the parent, never the latest child opening. -/
private def children (writes : Bool) (entry endState : State) :
    List Observation → List (Kind × FrameReplay.Node) → Bool
  | [], [] => true
  | h :: os, (kind,.frame j f o [] w) :: cs =>
    h == ⟨kind,f,o.exit,o.gasLeft⟩ && o.observed.isEmpty &&
    restored entry endState f.owner w &&
    (if kind == .staticCall then
      f.readOnly && w.persistent.isEmpty && w.transient.isEmpty &&
        j.ledger.state.logs == o.pending.ledger.state.logs &&
        j.ledger.state.refund == o.pending.ledger.state.refund
    else writes && kind == .call 0) &&
    children writes entry endState os cs
  | _, _ => false

/-- Receipt data alone never proves exhaustion. Empty trees use the leaf
    checker. Nonempty trees pin every child to its actual position in the
    original execution and check the rollback of all completed stores. -/
def rolledBack (writes : Bool) (j : State) (f : Frame) (o : Outcome)
    (cs : List (Kind × FrameReplay.Node)) (w : FrameReplay.Writes) : Bool :=
  let pre := j.ledger.state
  let post := o.pending.ledger.state
  o.exit == .exception && o.gasLeft == 0 &&
    pre.logs == post.logs && pre.refund == post.refund &&
    restored j o.pending f.owner w && children writes j o.pending o.observed cs &&
    if cs.isEmpty then LeafBudget.check j f w else check j f w cs

/-- The provider profile only permits isolated queries. -/
def verified (j : State) (f : Frame) (o : Outcome)
    (cs : List (Kind × FrameReplay.Node)) (w : FrameReplay.Writes) : Bool :=
  !cs.isEmpty && rolledBack false j f o cs w

end FormalEVM.IR.Auto.Batch.QueryBudget

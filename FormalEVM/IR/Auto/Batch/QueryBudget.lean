import FormalEVM.IR.Auto.Batch.LeafBudget

/-! Reproduce a parent's exceptional halt after an arbitrary number of
    isolated read-only queries. No child answer or gas charge is supplied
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

/-- Reconstruct every STATICCALL using the original fuel. Also pin its
    calldata, return data, gas and ordering against the outer receipt. -/
private def scan (target : FrameReplay.Writes) :
    Nat → Process → FrameReplay.Writes → List Observation → Bool
  | 0, _, _, _ => false
  | fuel+1, p, w, rest =>
    let a := FrameReplay.advanceFrame p w
    match a.1 with
    | .next q => scan target fuel q a.2 rest
    | .enter t => Id.run do
      if Calls.precompile t.child.codeAt || t.msg.kind != .staticCall then return false
      let some r := FrameReplay.drive t.entry fuel (start t.entry t.child) [] {} | return false
      let h :: tail := rest | return false
      if !r.children.isEmpty || !r.result.observed.isEmpty ||
          (r.result.exit == .exception && !LeafBudget.check t.entry t.child {}) ||
          h != ⟨t.msg.kind,t.child,r.result.exit,r.result.gasLeft⟩ then return false
      return scan target fuel (resume t r.result) w tail
    | .halt .exception 0 =>
      rest.isEmpty && w.persistent == target.persistent && w.transient == target.transient &&
        LeafBudget.progress (step (LeafBudget.topUp p 65536))
    | _ => false

def check (j : State) (f : Frame) (w : FrameReplay.Writes) (os : List Observation) :=
  !Calls.precompile f.codeAt && !os.isEmpty && scan w (f.gas+1) (start j f) {} os

private theorem sound (w : FrameReplay.Writes) (n : Nat) (p : Process)
    (done : FrameReplay.Writes) (os : List Observation)
    (h : scan w n p done os = true) : Exhausted n p := by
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

theorem check_sound {j : State} {f : Frame} {w : FrameReplay.Writes} {os : List Observation}
    (h : check j f w os = true) : Exhausted (f.gas+1) (start j f) :=
  sound w _ _ _ _ (Bool.and_eq_true_iff.mp h).2

private def isolated : List Observation → List (Kind × FrameReplay.Node) → Bool
  | [], [] => true
  | h :: os, (.staticCall,.frame j f o [] w) :: cs =>
    f.readOnly && h == ⟨.staticCall,f,o.exit,o.gasLeft⟩ &&
    o.observed.isEmpty && w.persistent.isEmpty && w.transient.isEmpty &&
    j.ledger.state.logs == o.pending.ledger.state.logs &&
    j.ledger.state.refund == o.pending.ledger.state.refund && isolated os cs
  | _, _ => false

/-- Pin the child nodes to the actual observations and require rollback of
    every completed store, including transient ones, on parent exhaustion. -/
def verified (j : State) (f : Frame) (o : Outcome)
    (cs : List (Kind × FrameReplay.Node)) (w : FrameReplay.Writes) : Bool :=
  let pre := j.ledger.state
  let post := o.pending.ledger.state
  o.exit == .exception && o.gasLeft == 0 && !cs.isEmpty &&
    pre.logs == post.logs && pre.refund == post.refund &&
    j.ledger.balance f.owner == o.pending.ledger.balance f.owner &&
    w.persistent.all (fun k => pre.current f.owner k == post.current f.owner k) &&
    w.transient.all (fun k => pre.transient f.owner k == post.transient f.owner k) &&
    isolated o.observed cs && check j f w o.observed

end FormalEVM.IR.Auto.Batch.QueryBudget

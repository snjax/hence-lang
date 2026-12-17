import FormalEVM.IR.Auto.Batch.QueryBudget

/-! A paid or nested service may run out of gas after its callees have
already committed. Use the real machine for every child answer, preserve
their observation order and check every touched balance and slot against
the opening of the interrupted service. -/
namespace FormalEVM.IR.Auto.Batch.QueryBudget
open World World.Execution

private def supported (k : Kind) : Bool := k != .delegateCall

private def sameState (j k : State) (f : Frame) (w : FrameReplay.Writes) : Bool :=
  let a := j.ledger.state
  let b := k.ledger.state
  j.depth == k.depth && a.timestamp == b.timestamp && a.logs == b.logs &&
    a.refund == b.refund && j.ledger.code f.codeAt == k.ledger.code f.codeAt &&
    j.ledger.nonce f.owner == k.ledger.nonce f.owner &&
    j.ledger.balance f.sender == k.ledger.balance f.sender &&
    j.warm f.owner == k.warm f.owner && restored j k f.owner w &&
    w.persistent.all (fun i => a.original f.owner i == b.original f.owner i &&
      j.warmSlot f.owner i == k.warmSlot f.owner i)

/-- The child subtree already comes from the machine. Recheck only the
cause of an exceptional stop here. Descendants are matched separately. -/
private def justified (j : State) (f : Frame) (o : Outcome)
    (cs : List (Kind × FrameReplay.Node)) (w : FrameReplay.Writes) : Bool :=
  o.exit != .exception ||
    if cs.isEmpty then LeafBudget.check j f w
    else checkWith supported (fun _ _ _ => true) j f w cs

private def sameTree (opening closed : State) :
    Nat → Kind × FrameReplay.Node → Kind × FrameReplay.Node → Bool
  | 0, _, _ => false
  | depth+1, (k,.frame j f o cs w), (k',.frame j' f' o' cs' w') =>
    supported k && k == k' && f == f' && f.owner == f.codeAt &&
    o.exit == o'.exit && o.gasLeft == o'.gasLeft && o.observed == o'.observed &&
    w.persistent == w'.persistent && w.transient == w'.transient &&
    sameState j j' f w && sameState o.pending o'.pending f w &&
    sameState opening closed f w && justified j f o cs w &&
    cs.length == cs'.length &&
    (cs.zip cs').all (fun (a,b) => sameTree opening closed depth a b)

private def acceptTree (j closed : State) (t : Call) (r : FrameReplay.Run)
    (claim : Kind × FrameReplay.Node) : Bool :=
  sameTree j closed 1024
    (t.msg.kind,.frame t.entry t.child r.result r.children r.writes) claim

private def observed (cs : List (Kind × FrameReplay.Node)) : List Observation :=
  cs.flatMap fun (kind,.frame _ f o _ _) => ⟨kind,f,o.exit,o.gasLeft⟩ :: o.observed

/-- Only used for service frames from FrameReplay.run. The provider and
client profiles keep their narrower restrictions on calls and payments. -/
def service (j : State) (f : Frame) (o : Outcome)
    (cs : List (Kind × FrameReplay.Node)) (w : FrameReplay.Writes) : Bool :=
  f.owner == f.codeAt && o.exit == .exception && o.gasLeft == 0 &&
    sameState j o.pending f w && o.observed == observed cs &&
    if cs.isEmpty then LeafBudget.check j f w
    else checkWith supported (acceptTree j o.pending) j f w cs

theorem service_sound {j : State} {f : Frame} {o : Outcome}
    {cs : List (Kind × FrameReplay.Node)} {w : FrameReplay.Writes}
    (h : service j f o cs w = true) :
    LeafBudget.Exhausted (start j f) ∨ Exhausted (f.gas+1) (start j f) := by
  have why := (Bool.and_eq_true_iff.mp h).2
  split at why
  · exact .inl (LeafBudget.check_sound why).2.2
  · exact .inr (checkWith_sound why)

end FormalEVM.IR.Auto.Batch.QueryBudget

import Hence.Market.Exact.Progress
import Hence.Market.NextSwap

/-! Input-only progress for every direct swap and empty calldata. Early
    failures need no child coverage. Otherwise check the token and only
    the potential ETH recipient, including the payer of an exact-output
    order that may need a refund. -/
namespace Hence.Market.Direct
open World World.Execution
open Market.Exact
set_option maxRecDepth 30000
set_option maxHeartbeats 450000
attribute [local irreducible] run project

namespace Meter
def paymentCovered (k : Arm) (j : State) (sender recipient : Address) : Bool :=
  match k with
  | .ether .output _ => paymentTarget j sender
  | .token .. => paymentTarget j recipient
  | _ => true

variable {j : State} {d : Snapshot} {p : Process} {asset dst : Address} {sold bought n : Nat}
    {k : Arm}

private theorem coveredAfterRead {q : Process} {target : Address}
    (ok : paymentCovered k p.journal p.env.sender target = true)
    (ledger : q.journal.ledger = (requesting d k p).journal.ledger)
    (sender : q.env.sender = (requesting d k p).env.sender) :
    paymentCovered k q.journal q.env.sender target = true := by
  have holds {x : Address} (a : paymentTarget p.journal x = true) :
      paymentTarget q.journal x = true :=
    paymentTarget.keep (paymentTarget.acquire a p.env.owner)
      (by rw [ledger]; rfl) (by rw [ledger]; rfl)
  rw [sender]
  change paymentCovered k q.journal p.env.sender target = true
  cases k <;> (try cases ‹DSL.Exchange.Exact›) <;> first | rfl | exact holds ok

private theorem deliverClosed (ok : leaf p.journal.ledger.code asset = true) :
    Closed j (deliver j asset sold bought n dst p) :=
  .low (.transfer ok (fun _ => .returned))

private theorem collectClosed (ok : leaf p.journal.ledger.code asset = true) :
    Closed j (collect j asset sold bought n dst p) :=
  .low (.transfer ok (fun _ => .returned))

private theorem settleClosed (ok : leaf p.journal.ledger.code asset = true)
    (paid : paymentCovered k p.journal p.env.sender dst = true) :
    Closed j (settle j asset d k n dst p) := by
  cases k <;> (try cases ‹DSL.Exchange.Exact›) <;>
    simp only [settle,limit] <;> split <;> try exact .rejected
  all_goals first
    | exact .low (deliverClosed ok)
    | exact .low (.low (.sendTo paid fun q eq => collectClosed (eq.symm ▸ ok)))
    | skip
  unfold refund
  dsimp only
  split
  · exact .low (.low (.sendTo paid fun q eq => .low (deliverClosed (eq.symm ▸ ok))))
  · exact .low (.low (.low (deliverClosed ok)))

private theorem pricedClosed (ok : leaf p.journal.ledger.code asset = true)
    (paid : paymentCovered k p.journal p.env.sender (recipient d k) = true) :
    Closed j (priced j asset d k p) := by
  unfold priced
  dsimp only
  split
  · exact .rejected
  · exact .low (settleClosed ok paid)

def children (d : Snapshot) (k : Arm) (p : Process) (asset : Address) : Bool :=
  !k.accepted d || p.env.readOnly ||
    (leaf p.journal.ledger.code asset &&
      paymentCovered k p.journal p.env.sender (recipient d k))

theorem tradeClosed (pass : children d k p asset = true) :
    Closed j (trade j asset d k p) := by
  unfold trade
  dsimp only
  split
  next accept =>
    split
    · exact .exception
    next mutable =>
      split
      · exact .exception
      simp only [children,accept,Bool.not_true,mutable,Bool.false_or,Bool.and_eq_true] at pass
      refine .queryLedger ?_ ?_
      · exact pass.1
      intro q eq sender
      apply pricedClosed
      · rw [eq]; exact pass.1
      · exact coveredAfterRead pass.2 eq sender
  · exact .rejected

end Meter

def covered (k : Arm) (j : State) (f : Frame) : Bool :=
  if j.ledger.state.transient f.owner 0 = 0 then
    if f.gas < IR.GatedBucket.fee plan f then true
    else Meter.children (snapshot (start j f)) k (entered j f k.pc) (Meter.token j f.owner)
  else true

theorem closed {j : State} {f : Frame} {k : Arm} (ok : covered k j f = true) :
    Closed j (execute k j f) := by
  unfold covered at ok
  unfold execute
  split
  next free =>
    rw [ite_eq_left free] at ok
    split
    · exact .exception
    next enough => exact Meter.tradeClosed (by rwa [ite_eq_right enough] at ok)
  · unfold Gate.refusal
    split
    · exact .exception
    · exact ⟨_,rfl,.inr ⟨rfl,.inl rfl⟩⟩

end Hence.Market.Direct

namespace Hence.Market.Replay.Next
open IR.Auto.ServiceReplay World World.Execution
attribute [local irreducible] run project Market.Direct.execute
set_option maxRecDepth 30000

/-- Sufficient only. Covers the request without running the parent or
    children, even if a later failure will undo an earlier payment. -/
def checkSwap (who : List Nat) (owner : Address) (k : State) (i : Request) : Bool :=
  eligible who owner k i && (swapArm i.frame).any fun arm =>
    Market.Direct.covered arm (i.credit k) i.frame

def Transfers (who : List Nat) (owner : Address) (k : State) : Prop :=
  ∀ i, checkSwap who owner k i = true →
    ∃ o, swap who owner k i = some (some o) ∧
      driveJournal k [i] = some ([i.record k o],i.settle k o) ∧ Exact.Terminal (i.credit k) o

theorem transfers {who : List Nat} {owner : Address} {k : State}
    (h : Swaps who owner k) : Transfers who owner k := by
  intro i pass
  obtain ⟨ok,covers⟩ := Bool.and_eq_true_iff.mp pass
  cases sel : swapArm i.frame with
  | none => simp only [sel,Option.any_none,Bool.false_eq_true] at covers
  | some arm =>
    rw [sel,Option.any_some] at covers
    obtain ⟨o,done,exit⟩ := Market.Direct.closed covers
    have result := (swap_selected ok sel).trans (congrArg some done)
    exact ⟨o,result,h i (some o) result,exit⟩

end Hence.Market.Replay.Next

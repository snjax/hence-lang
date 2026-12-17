import FormalEVM.IR.Auto.Batch.PairGatedSeries

namespace TestPairGatedSeries
open FormalEVM EVM IR.Auto IR.Auto.Batch PairProxy World.Execution Proof.Account.Proxy ServiceReplay
variable {α β : Type} {left : Model α} {right : Model β} {extend : α → β}
  {d : Config} {addr : World.Address} {j : State} {xs : List ServiceReplay.Request}
  {origin : α} {qs : List RecordedCall}

-- Distinct images, both key domains and the reached-state support rule
-- are inputs. No outcome, retained flag or chosen implementation is inferred
-- from a supplied trace.
example (h : Delivers left right d extend)
    (code : Implementations d addr left.code right.code j.ledger)
    (host : j.ledger.code addr = d.gatedRuntime)
    (ok : apart (footprint left right xs) = true) (inputs : Requests addr xs)
    (initial : Tracks left right (PairScope.scope (footprint left right xs)) (.inl origin) (project j addr))
    (ready : ReadySeries left right extend d addr (footprint left right xs) j xs origin) :
    GatedExecutes left right extend d addr (footprint left right xs) j xs (.inl origin) := by
  have domain := inputs.inputs left right
  fail_if_success exact h.series code host ok domain initial DSL.Fixed.History.nil
  fail_if_success exact h.series (entries := []) code host rfl domain initial DSL.Fixed.History.nil ready
  fail_if_success exact h.series (xs := xs.reverse) code host ok domain initial DSL.Fixed.History.nil ready
  exact h.series code host ok domain initial DSL.Fixed.History.nil ready

-- Authorization is stated on physical inputs with the gate included.
-- Only the projected records can use the inner administrative threshold.
example (policy : GatedControlled d qs) : Controlled d (qs.map charge) := by
  fail_if_success have _ : Controlled d qs := policy.controlled
  exact policy.controlled

example (policy : GatedControlled d qs) (q : RecordedCall) (mem : q ∈ qs)
    (hit : EVM.read 4 q.frame.data = Proof.Account.Proxy.selector)
    (short : q.frame.gas < 115 + adminNeed q.entry q.frame) :
    q.receipt.exit.success ≠ true :=
  fun success => Nat.not_le_of_lt short ((policy q mem hit).mp success).2

-- Even when a discarded upgrade succeeded, the next committed state
-- starts at the original version.
example {z last : Sum α β} {live : LP.Scope} {q : RecordedCall}
    (dropped : q.keep = false)
    (audit : Audit left right extend d live z [charge q] last) : last = z := by
  cases audit with
  | cons _ _ _ tail =>
    simp only [charge,dropped,Bool.false_eq_true,ite_false] at tail
    cases tail
    rfl

end TestPairGatedSeries

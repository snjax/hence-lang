import FormalEVM.IR.Auto.Batch.PairRelay
import FormalEVM.IR.Auto.ProxyGate

namespace TestPairRelay
open FormalEVM EVM IR.Auto IR.Auto.Batch PairProxy World.Execution Proof.Account.Proxy
variable {α β : Type} {left : Model α} {right : Model β} {d : Config}
  {j : State} {f : World.Frame} {entries : List PairScope.Key} {z : Sum α β}
  {live : LP.Scope}

-- The common input domain must be certified for both versions. In particular,
-- an installation without a free lock or a replay with swapped images cannot
-- discharge the rule for entering DELEGATECALL.
example (early : left.SafeHost d.gatedRuntime) (late : right.SafeHost d.gatedRuntime)
    (installed : ServiceReplay.Installed d.gatedRuntime j f)
    (first : j.ledger.code d.first = left.code) (second : j.ledger.code d.second = right.code)
    (one : World.Calls.precompile d.first = false) (two : World.Calls.precompile d.second = false)
    (unlocked : ¬ Gate.locked j f.owner) (apartKeys : apart entries = true)
    (keys : Supports left right entries f)
    (pre : Tracks left right (PairScope.scope entries) z (project j f.owner)) :
    Selected left right d j f (PairScope.scope entries) z := by
  have applyHost : Relay left right d d.gatedRuntime := PairProxy.relay (d := d) early late
  fail_if_success exact applyHost installed second first one two unlocked apartKeys keys pre
  fail_if_success exact applyHost installed first second one two unlocked (entries := []) rfl keys pre
  fail_if_success exact applyHost installed first second one two apartKeys keys pre
  exact applyHost installed first second one two unlocked apartKeys keys pre

-- The version tag selects code, not a slot in a list supplied by the caller.
example {a : α} (selected : Selected left right d j f live (.inl a)) :
    (child d j f).codeAt = d.first := by
  fail_if_success
    have _ : (child d j f).codeAt = d.second := selected.chosen
  exact selected.chosen

example {b : β} (selected : Selected left right d j f live (.inr b)) :
    (child d j f).codeAt = d.second := selected.chosen

-- Existence depends on the selected program alone. Every outcome preserves
-- the tag, including when the implementation reverted or ran out of gas.
example (selected : Selected left right d j f live z) (support : RequestsAt left right d j f z) :
    ∃ out, World.Execution.run (ticket d j f).entry (child d j f) = some out ∧
      ProxyJournal.unchanged j f (.delegated out) = true := by
  obtain ⟨out,ran⟩ := selected.existsReceipt support
  exact ⟨out,ran,beq_iff_eq.mpr (selected.unchanged ran)⟩

-- The actual primary ledger entry can be gas-adjusted after a checked gate.
example (install : ServiceReplay.Installed d.gatedRuntime j f) :
    ServiceReplay.Installed d.gatedRuntime j {f with gas := f.gas - 115} :=
  ⟨install.direct,install.image,install.native⟩

end TestPairRelay

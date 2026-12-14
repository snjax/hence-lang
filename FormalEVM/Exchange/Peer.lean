import FormalEVM.Exchange.Service
import FormalEVM.IR.ServiceCall

namespace FormalEVM.Exchange.Service.Full
open EVM IR.ServiceRoute DSL.Service DSL.Exchange.Full

private theorem peers : peerABI.functions.all (fun s =>
    decide (DSL.Ty.unit ∉ s.inputs ∧ (⟨s.name,s.canonical,s.inputs⟩ : Endpoint) ∈ program.endpoints)) =
    true := by decide +kernel

/-- All three imported peer signatures are implemented by this program.
    For any well-typed arguments they select the right arm in a second
    exchange, with the payment and the argument list left unchanged. -/
theorem peer {sig : DSL.Signature} {args : List Nat} (member : sig ∈ peerABI.functions)
    (typed : sig.accepts args = true) (to amount : Nat) (dep : DSL.Dependency) :
    ∃ i, message (.abi to amount sig args dep .closed) = some i ∧
      i.value = amount ∧ route program i = (.named sig.name,args) := by
  obtain ⟨scalar,linked⟩ := of_decide_eq_true (List.all_eq_true.mp peers sig member)
  let call := Invocation.abi to amount sig args dep .closed
  obtain ⟨i,encoded⟩ := message_exists (call := call) ⟨scalar,typed⟩
  obtain ⟨value,classified⟩ := agrees DSL.Exchange.Full.valid distinct (call := call) linked encoded
  have yes : program.canonical.contains sig.canonical = true := by
    rw [List.contains_iff_mem,← canonical]
    exact List.mem_map_of_mem (f := Endpoint.canonical) linked
  exact ⟨i,encoded,value,by simpa only [call,Invocation.select,yes,↓reduceIte,Invocation.args]
    using classified⟩

theorem native (to amount : Nat) :
    message (.send to amount) = some ⟨[],amount⟩ ∧
    route program ⟨[],amount⟩ = (.empty,[]) :=
  ⟨rfl,empty rfl⟩

end FormalEVM.Exchange.Service.Full

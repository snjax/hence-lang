import FormalEVM.Market.Route.Order
import FormalEVM.IR.ServiceWords

namespace FormalEVM.Market.Route
open DSL.Exchange.Full.Route (Order)
open Peer (word)
set_option maxRecDepth 12000
set_option maxHeartbeats 600000

def Kind.types (k : Kind) : List DSL.Ty :=
  [.uint,.uint,.uint,.uint,.address] ++ if k.transfer then [.address] else []

def Kind.endpoint (k : Kind) : DSL.Service.Endpoint :=
  let name := (k.order ⟨[],0⟩).name
  let sig : DSL.Signature := ⟨name,k.types,.uint,.nonpayable⟩
  ⟨name,sig.canonical,k.types⟩

theorem Kind.name (k : Kind) (i : EVM.Input) : k.endpoint.name = (k.order i).name := by
  obtain ⟨m,e,t⟩ := k
  cases t <;> simp [endpoint,Order.name,order]

theorem Kind.decode_iff (k : Kind) (i : EVM.Input) (long : 4 ≤ i.data.length) (xs : List Nat) :
    DSL.Service.decode k.endpoint.types ((i.data.drop 4).map UInt8.toNat) = some xs ↔
      k.Clean i ∧ xs = (k.order i).args := by
  have fits (bs : EVM.Bytes) : EVM.read 32 bs < 2^256 := EVM.read_lt 32 bs
  rw [IR.ServiceRoute.decode_iff long,Clean,valid]
  change (4 + 32*k.types.length ≤ i.data.length ∧ _ ∧ _) ↔ _
  obtain ⟨m,e,t⟩ := k
  cases t <;> simp [types,endpoint,order,Order.args,size,IR.ServiceRoute.values,List.range_succ,
    DSL.Ty.fits,word,fits,and_assoc]

theorem Kind.decode_none (k : Kind) (i : EVM.Input) (long : 4 ≤ i.data.length) :
    DSL.Service.decode k.endpoint.types ((i.data.drop 4).map UInt8.toNat) = none ↔ ¬ k.Clean i := by
  constructor
  · intro bad ok
    have h := (k.decode_iff i long _).mpr ⟨ok,rfl⟩
    rw [bad] at h
    contradiction
  · intro bad
    cases h : DSL.Service.decode _ _ with
    | none => rfl
    | some xs => exact (bad ((k.decode_iff i long xs).mp h).1).elim

end FormalEVM.Market.Route

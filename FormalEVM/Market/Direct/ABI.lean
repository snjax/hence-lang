import FormalEVM.Market.Direct.Plan
import FormalEVM.IR.ServiceWords

namespace FormalEVM.Market.Direct.Arm
open DSL DSL.Service DSL.Exchange DSL.Exchange.Full.Trade World.Execution
set_option maxRecDepth 32000
set_option maxHeartbeats 700000

private def endpointFor (name : String) (e : Exact) (to : Bool) (base : List Ty) : Endpoint :=
  let name := name ++ (if to then "Transfer" else "Swap") ++ (if e == .input then "Input" else "Output")
  let types := base ++ if to then [.address] else []
  ⟨name,Signature.canonical ⟨name,types,.uint,.nonpayable⟩,types⟩

/-- Only named methods appear in the dispatch table. Empty calldata
    uses the receive path and has no selector or arguments. -/
def endpoint : Arm → Endpoint
  | .ether e to => endpointFor "ethToToken" e to [.uint,.uint]
  | .token e to => endpointFor "tokenToEth" e to [.uint,.uint,.uint]
  | .receive => ⟨"","",[]⟩

theorem target_eq (d : Snapshot) (k : Arm) (named : k ≠ .receive) :
    (k.order d).target = .named k.endpoint.name := by
  cases k <;> (try cases ‹Bool›) <;> first | rfl | contradiction

theorem values_eq (d : Snapshot) (k : Arm) :
    IR.ServiceRoute.values d.input.data 4 k.endpoint.types.length = (k.order d).args := by
  cases k <;> (try cases ‹Bool›) <;> rfl

theorem fits_eq (d : Snapshot) (k : Arm) :
    ((k.endpoint.types.zip (k.order d).args).all fun (t,n) => t.fits n) = k.clean d := by
  have fit (n : Nat) : arg d n < 2^256 := EVM.read_lt 32 _
  cases k <;> (try cases ‹Bool›) <;>
    simp [endpoint,endpointFor,order,Order.args,Ty.fits,fit,clean]

theorem decode_iff (d : Snapshot) (k : Arm) (long : 4 ≤ d.input.data.length) (xs : List Nat) :
    Service.decode k.endpoint.types ((d.input.data.drop 4).map UInt8.toNat) = some xs ↔
      (k.width ≤ d.input.data.length ∧ k.clean d = true) ∧ xs = (k.order d).args := by
  rw [IR.ServiceRoute.decode_iff long,values_eq,fits_eq,and_assoc]
  cases k <;> (try cases ‹Bool›) <;> first | rfl | simp [endpoint,width,long]

theorem decode_none (d : Snapshot) (k : Arm) (long : 4 ≤ d.input.data.length) :
    Service.decode k.endpoint.types ((d.input.data.drop 4).map UInt8.toNat) = none ↔
      ¬ (k.width ≤ d.input.data.length ∧ k.clean d = true) := by
  constructor
  · intro h ok
    rw [(decode_iff d k long _).mpr ⟨ok,rfl⟩] at h
    contradiction
  · intro bad
    cases h : Service.decode k.endpoint.types ((d.input.data.drop 4).map UInt8.toNat) with
    | none => rfl
    | some xs => exact False.elim (bad ((decode_iff d k long xs).mp h).1)

end FormalEVM.Market.Direct.Arm

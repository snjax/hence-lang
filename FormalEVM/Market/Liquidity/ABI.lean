import FormalEVM.IR.ServiceWords
import FormalEVM.Token.Decode

namespace FormalEVM.Market.Liquidity
open Token (arg)

def endpoint (depositing : Bool) : DSL.Service.Endpoint :=
  let name := if depositing then "addLiquidity" else "removeLiquidity"
  let ts := List.replicate (if depositing then 3 else 4) DSL.Ty.uint
  ⟨name,DSL.Signature.canonical ⟨name,ts,.uint,.nonpayable⟩,ts⟩

def args (depositing : Bool) (i : EVM.Input) :=
  if depositing then [arg i 4,arg i 36,arg i 68]
  else [arg i 4,arg i 36,arg i 68,arg i 100]

def size (depositing : Bool) := if depositing then 100 else 132

theorem decode_iff (depositing : Bool) (i : EVM.Input) (long : 4 ≤ i.data.length) (xs : List Nat) :
    DSL.Service.decode (endpoint depositing).types ((i.data.drop 4).map UInt8.toNat) = some xs ↔
    size depositing ≤ i.data.length ∧ xs = args depositing i := by
  rw [IR.ServiceRoute.decode_iff long]
  have values : IR.ServiceRoute.values i.data 4 (endpoint depositing).types.length = args depositing i := by
    cases depositing <;> rfl
  have fits (n : Nat) : arg i n < 2^256 := EVM.read_lt 32 _
  rw [values]
  cases depositing <;> simp [endpoint,size,args,List.replicate_succ,DSL.Ty.fits,fits]

theorem decode_none (depositing : Bool) (i : EVM.Input) (long : 4 ≤ i.data.length) :
    DSL.Service.decode (endpoint depositing).types ((i.data.drop 4).map UInt8.toNat) = none ↔
    i.data.length < size depositing := by
  constructor
  · intro bad
    apply Nat.lt_of_not_ge
    intro h
    have yes := (decode_iff depositing i long _).mpr ⟨h,rfl⟩
    rw [bad] at yes
    contradiction
  · intro short
    cases h : DSL.Service.decode _ _ with
    | none => rfl
    | some xs => exact (Nat.not_le_of_lt short ((decode_iff depositing i long xs).mp h).1).elim

end FormalEVM.Market.Liquidity

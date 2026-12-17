import FormalEVM.DSL.Fixed.Balances
import FormalEVM.IR.Auto.Batch.ProjectDirect

/-! ABI-derived key checks for arbitrary future calls. -/
open FormalEVM DSL.Fixed DSL.Fixed.Concise
contract Permission (s, _msg) {
  state limits : Nat[address, address]
  view allowance(owner : address, spender : address) : uint256 => s.limits owner spender
}

namespace TestProjectDirect
open World IR.Auto IR.Auto.Batch ProjectReplay.ProjectSymbolic

def read (a b : Nat) : Bytes := [0xdd,0x62,0xed,0x3e] ++ EVM.write 32 a ++ EVM.write 32 b

def call (x : Address) (data : Bytes) : ServiceReplay.Request :=
  {frame := ⟨x,x,45,0,data,0,true⟩, opening := some {}}

def keys := rootKeys Permission.methods [0] [] 21

#guard directCalls 21 [(1,22)] [call 21 [],call 22 [0xdd]]
#guard !directCalls 21 [(1,22)] [call 23 []]
#guard keys [call 21 (read 17 42),call 22 (read 59 1)] == [(17,42)]
#guard keys [call 21 ((read 17 42) ++ [7])] == [(17,42)]
#guard keys [call 21 (read 17 42).dropLast,call 21 (read 1 (2^160)),call 21 []] == []
#guard keys [call 21 (read (2^160 + 17) 42),call 21 (0xff :: (read 17 42).tail)] == []

-- Exercise both branches with a deliberately colliding digest.
#guard PairScope.check (fun _ => 0) [(1,2),(1,2)]
#guard !PairScope.check (fun _ => 0) [(1,2),(2,1)]

example : ∃ a ∈ [(1,2),(2,1)], ∃ b ∈ [(1,2),(2,1)], (0 : Nat) = 0 ∧ a ≠ b :=
  PairScope.conflict (digest := fun _ => 0) (by native_decide)

-- A shared image does not let a provider use another address's keys.
open IR Proof ProjectReplay ProjectNetwork
example {σ : Type} {x : Address} {images : Images} {ps : List Deploy} {c : Deploy}
    {i : Nat} {boot rt : Bytes} {p0 : Timed.Plan} {ctor : Constructor σ}
    {slots : σ → List Nat} {pairs : σ → Nat → Nat → Nat} {safe : σ → Prop}
    {p : Bucket.Plan} {events : List Event} {ds : List (Endpoint σ)}
    {gs : List (IR.Auto.Coverage.Group σ)} {r w : List Nat} :
    ResolvesAll (providerDomain x ds r w)
      (provider images (history images ps c) i x boot rt p0 ctor slots pairs safe p events ds gs r w)
      (providerResult images (history images ps c) i x boot rt p0 ctor slots pairs safe p events ds gs r w) := by
  fail_if_success
    have : ResolvesAll (providerDomain 19 ds r w)
        (provider images (history images ps c) i x boot rt p0 ctor slots pairs safe p events ds gs r w)
        (providerResult images (history images ps c) i x boot rt p0 ctor slots pairs safe p events ds gs r w) :=
      ProjectSymbolic.providerKeys
  exact ProjectSymbolic.providerKeys (x := x)

end TestProjectDirect

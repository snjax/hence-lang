import FormalEVM.IR.Auto.Batch.TokenValues

namespace FormalEVM.IR.Auto.Batch.Timed.TestTokenValues
open EVM DSL.Fixed Coverage FrameProof
set_option maxHeartbeats 1000000

-- One table, two tokens and three read signatures. Calling a view from
-- a mutating method must be accepted even while the caller is locked.
def methods : List (Endpoint Nat) :=
  [query "available" [] .uint (fun _ c => readWord 30 "balanceOf" [c.sender]),
   query "issued" [] .uint (fun _ _ => readWord 40 "totalSupply" []),
   action "sync" [] (fun _ c => show DSL.Fixed.Flow (DSL.Fixed.Result Nat) from do
     let n ← readWord 30 "allowance" [c.sender,c.self]
     pure ⟨n,[],[]⟩),
   action "pay" [] (fun s c => show DSL.Fixed.Flow (DSL.Fixed.Result Nat) from do
     transfer 30 c.sender 1
     unchanged s)]

def groups : List (Group Nat) := [⟨[0,1,2],.remote (fun _ => True)⟩,⟨[3],.sequence (fun _ => True)⟩]
def targets (_ : Nat) := [30,40]
def headers : List Header := [
  ⟨"balanceOf",[.scalar .address],[.scalar .uint],true⟩,
  ⟨"totalSupply",[],[.scalar .uint],true⟩,
  ⟨"allowance",[.scalar .address,.scalar .address],[.scalar .uint],true⟩,
  (PostExpr.payment 0 0 0).method]

theorem uses : FixedPeers targets methods ∧ Interfaces headers methods := by
  verify_interfaces methods with targets and headers
    [readWord,transfer,send,PostExpr.payment] [readWord,transfer,send,unchanged]

example {init rt : Bytes} {plan : Plan} {ctor : Constructor Nat}
    {encode : Nat → List Nat} {inv : Nat → Prop} {router : Bucket.Plan}
    {events : List Event} {ready : Nat → Storage.State → Prop}
    (cert : Certified init rt plan ctor encode inv router events methods groups ready)
    (inj : ∀ x y, encode x = encode y → x = y) :
    BoundTokenValues rt router methods groups encode ready headers targets ∧
    BoundTokenEffects rt router methods groups encode ready headers targets := by
  have effects : TokenPeer.Effects headers Token.code := TokenPeer.effects (by decide +kernel)
  exact ⟨cert.tokenValues effects uses,
    (cert.allTokenEffects effects inj (by verify_token_actions methods)).bound uses.1 uses.2⟩

def bal : Request := ⟨30,TokenPeer.interface .balanceOf,[7]⟩
def lim : Request := ⟨30,TokenPeer.interface .allowance,[7,8]⟩
def supply : Request := ⟨40,TokenPeer.interface .totalSupply,[]⟩
def tr : Transcript :=
  [(bal,.returned [26]),(lim,.reverted),(supply,.returned [10^24]),(bal,.returned [26])]

example : Calls.readKeys tr 30 (.balance 7) := by
  simp [Calls.readKeys,tr,bal,lim,supply,Calls.readCells]; decide
example : Calls.readKeys tr 30 (.allowance 7 8) := by
  simp [Calls.readKeys,tr,bal,lim,supply,Calls.readCells]; decide
example : ¬ Calls.readKeys tr 30 (.allowance 8 7) := by
  simp [Calls.readKeys,tr,bal,lim,supply,Calls.readCells]
example : ¬ Calls.readKeys tr 40 (.balance 7) := by
  simp [Calls.readKeys,tr,bal,lim,supply,Calls.readCells]; decide
example : Calls.readCells supply = [] := rfl
example (s : DSL.State) : Calls.readValue lim s = some (s (DSL.Examples.Token.limit 7 8)) := rfl
example (s : DSL.State) : Calls.readValue bal s = some (s (DSL.Examples.Token.bal 7)) := rfl
example (s : DSL.State) : Calls.readValue supply s = some DSL.Examples.Token.supply := rfl

-- A different argument type changes the ABI even for the same method name.
def wrong : Header := ⟨"balanceOf",[.scalar .uint],[.scalar .uint],true⟩
example : TokenPeer.supports [wrong] = false := by decide +kernel
example (s : DSL.State) : Calls.readValue ⟨30,wrong,[7]⟩ s = none := by
  simp [Calls.readValue, show wrong ≠ TokenPeer.interface .balanceOf by decide +kernel]
example : Calls.readTariff bal {} = 2273 := rfl
example : Calls.readTariff bal (({} : Storage.State).touch (Token.balanceSlot 7)) = 273 := by
  simp [Calls.readTariff,bal,Storage.State.touch,Storage.sloadCost]

example : Calls.readTariff lim {} = 2366 := rfl
example : Calls.readTariff lim (({} : Storage.State).touch (Token.allowanceSlot 7 8)) = 366 := by
  simp [Calls.readTariff,lim,Storage.State.touch,Storage.sloadCost]

-- Distinguish a token transfer returning true from a read returning one.
example (s : DSL.State) : Calls.readValue (PostExpr.payment 30 8 1) s = none := rfl

#print axioms Calls.readOutcome
#print axioms Certified.tokenValues
end FormalEVM.IR.Auto.Batch.Timed.TestTokenValues

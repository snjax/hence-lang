import FormalEVM.IR.Auto.Batch.TokenCoverage

namespace FormalEVM.IR.Auto.Batch.Timed.TestTokenCoverage
open EVM DSL.Fixed Coverage FrameProof

/-- No assumptions on the responses of either token. -/
def methods : List (Endpoint Nat) :=
  [action "settle" [] (fun s c => show DSL.Fixed.Flow (DSL.Fixed.Result Nat) from do
    transferFrom 30 c.sender c.self 4
    transfer 30 11 4
    transfer 30 11 4
    transfer 40 12 1
    pure ⟨s,[],[]⟩)]

def groups : List (Group Nat) := [⟨[0],.sequence (fun _ => True)⟩]
def targets (_ : Nat) := [30,40]
def missing (_ : Nat) := [30]
def headers : List Header := [(PostExpr.payment 0 0 0).method,(PostExpr.collect 0 0 0 0).method]

theorem uses : FixedPeers targets methods ∧ Interfaces headers methods := by
  verify_interfaces methods with targets and headers
    [transfer,transferFrom,send,PostExpr.payment,PostExpr.collect] [transfer,transferFrom,send]

#guard_msgs (drop info) in
#check_failure (show FixedPeers missing methods ∧ Interfaces headers methods from by
  verify_interfaces methods with missing and headers
    [transfer,transferFrom,send,PostExpr.payment,PostExpr.collect] [transfer,transferFrom,send])

/-- A view returning a word equal to 1 is not a mutable ERC-20 call. -/
def mixed : List (Endpoint Nat) :=
  [action "mixed" [] (fun s c => show DSL.Fixed.Flow (DSL.Fixed.Result Nat) from do
    transfer 30 11 4
    send ⟨40,TokenPeer.interface .balanceOf,[c.self]⟩
    pure ⟨s,[],[]⟩)]

#guard_msgs (drop info) in
#check_failure (show ∀ d ∈ mixed, Classified mixed groups d from by
  verify_token_actions mixed)

def calls := Sends.predicted (methods[0].admit 0 ⟨9,7,0⟩ [])

example : Calls.footprint 7 30 calls = [
    .balance 9,.balance 7,.allowance 9 7,
    .balance 7,.balance 11,.balance 7,.balance 11] := rfl
example : Calls.footprint 7 40 calls = [.balance 7,.balance 12] := rfl
example : Calls.footprint 7 50 calls = [] := rfl
example : Calls.footprint 7 30 [PostExpr.payment 30 7 9] = [.balance 7,.balance 7] := rfl

def approval : Request := ⟨40,TokenPeer.interface .approve,[9,100]⟩
example : Calls.footprint 7 40 [approval] = [.allowance 7 9] := rfl
#guard_msgs (drop info) in
#check_failure (show Calls.footprint 7 40 [approval] = [.allowance 9 7] from rfl)

example {init rt : Bytes} {plan : Plan} {ctor : Constructor Nat}
    {encode : Nat → List Nat} {inv : Nat → Prop} {router : Bucket.Plan}
    {events : List Event} {ready : Nat → Storage.State → Prop}
    (cert : Certified init rt plan ctor encode inv router events methods groups ready)
    (inj : ∀ x y, encode x = encode y → x = y) :
    BoundTokenEffects rt router methods groups encode ready headers targets :=
  (cert.allTokenEffects (TokenPeer.effects (by decide +kernel)) inj (by verify_token_actions methods)).bound uses.1 uses.2

#print axioms Calls.coveredPrediction
#print axioms AllTokenEffects.bound
end FormalEVM.IR.Auto.Batch.Timed.TestTokenCoverage

"""Mutate one field at a time at the sequential forecast/EVM boundary."""
import subprocess

import lake_build


MODULE = "FormalEVM.IR.Auto.Batch.ForecastSeries"
PROGRAM = """
namespace FormalEVM.IR.Auto.Batch.Timed.Calls.Forecast.Transcripts
open EVM World.Execution DSL.Fixed FrameProof

-- 300 pulls four tokens from 400. In the next transaction it reads the
-- resulting balance, sends two to a fresh address, then reads again.
def batch : Batch :=
  { client := 300, creator := 100, args := [200], timestamp := 1,
    certifiedTokens := [{ address := 200, creator := 100, transfers := [(400,10)],
                          approvals := [(400,300,9)] }, {address := 201, creator := 100}],
    requests := [⟨400,[1,0],2⟩, ⟨500,[2],3⟩] }

def pull : Request := ⟨200,TokenPeer.interface .transferFrom,[400,300,4]⟩
def balance : Request := ⟨200,TokenPeer.interface .balanceOf,[300]⟩
def send : Request := ⟨200,TokenPeer.interface .transfer,[500,2]⟩

def program : List Request → List Nat → DSL.Fixed.Flow (DSL.Fixed.Result Unit)
  | [], vs => .done {state := (), values := vs}
  | r::rs, vs => .call r fun
    | .returned [v] => program rs (vs ++ [v])
    | _ => .fail

def plan (l : Ledger) (name : String) (rs : List Request) : Option Prediction := do
  let hs := rs.map (·.method)
  let p ← predict batch.peers batch.client false l hs (program rs [])
  return ⟨⟨name,100000,p.result.values,hs.map (·.canonical),p.cells⟩,p.dialogue,p.closing⟩

def predictions : List Prediction := (do
  let l ← prepare batch.client batch.certifiedTokens
  let first ← plan l "pull()" [pull]
  let second ← plan first.closing "split()" [balance,send,balance]
  pure [first,second] : Option (List Prediction)).getD []

-- Give the observed side independent wire selectors, results and slot values.
def child (isView : Bool) (selector : Nat) (args : List Nat) (word : Nat) : Observation :=
  ⟨if isView then .staticCall else .call 0,
   ⟨200,200,300,0,EVM.write 4 selector ++ payload args,60000,isView⟩,
   .returned (payload [word]),10000⟩
def pulled := child false 0x23b872dd [400,300,4] 1
def beforeSend := child true 0x70a08231 [300] 4
def sent := child false 0xa9059cbb [500,2] 1
def afterSend := child true 0x70a08231 [300] 2

def outcome (sentAmount : Nat) (words : List Nat) (obs : List Observation) : Outcome :=
  let slots := [(Token.balanceSlot 100,10^24-10),(Token.balanceSlot 300,4-sentAmount),
    (Token.balanceSlot 400,6),(Token.balanceSlot 500,sentAmount),(Token.allowanceSlot 400 300,5)]
  let state : Accounts := { current := fun t k =>
    if t = 200 then (slots.lookup k).getD 0
    else if t = 201 ∧ k = Token.balanceSlot 100 then 10^24 else 0 }
  ⟨{ledger := {state}}, .returned (payload words),1000,obs⟩

def first := outcome 0 [1] [pulled]
def second := outcome 2 [4,1,2] [beforeSend,sent,afterSend]
def receipts := [first,second]
def agree (os : List Outcome) (ps := predictions) (qs := batch.requests) :=
  (reconcile batch qs ps os).isSome
def agreesWith (obs : List Observation) := agree [first,{second with observed := obs}]

#guard predictions.length == 2
#guard agree receipts
#guard aligned batch predictions receipts
#guard ((reconcile batch batch.requests predictions receipts).map fun xs =>
  xs.map fun x => (x.1.returns,x.2.intrinsic,x.2.children.length)) ==
  some [([1],21020,1),([4,1,2],21016,3)]

-- Check order and length at both levels, including a missing final result.
#guard !agree []
#guard !agree [first]
#guard !agree (receipts ++ [second])
#guard !agree [second,first]
#guard !agree receipts (predictions.take 1)
#guard !agree receipts (predictions ++ predictions)
#guard !agree receipts predictions (batch.requests.take 1)
#guard !agree receipts predictions (batch.requests ++ batch.requests)
#guard !agreesWith [beforeSend,sent]
#guard !agreesWith [beforeSend,sent,afterSend,afterSend]
#guard !agreesWith [afterSend,sent,beforeSend]
#guard !agreesWith [beforeSend,sent,beforeSend]
#guard !agree [first,{second with exit := .returned (payload [4,1,4])}]
#guard !agree [first,{second with exit := .returned (payload [4,1,2] ++ [0])}]
#guard !agree [first,{second with exit := .reverted (payload [4,1,2])}]
#guard !agree [first,{second with exit := .exception}]
#guard !agree receipts (predictions.mapIdx fun i p => if i == 0 then
  {p with answer := {p.answer with returns := [2^256+1]}} else p)

-- Adding 2^256 preserves the bytes. A byte-only comparison would accept these.
#guard matchesChild batch (balance,4) beforeSend
#guard matchesChild batch (pull,1) pulled
#guard !matchesChild batch ({balance with args := [2^160+300]},4)
  (child true 0x70a08231 [2^160+300] 4)
#guard !matchesChild batch ({balance with args := [2^256+300]},4) beforeSend
#guard !matchesChild batch ({pull with args := [400,2^256+300,4]},1) pulled
#guard !matchesChild batch ({pull with args := [400,300,2^256+4]},1) pulled
#guard !matchesChild batch ({balance with target := 2^256+200},4) beforeSend
#guard !matchesChild batch ({balance with args := []},4) beforeSend
#guard !matchesChild batch ({balance with args := [300,0]},4) beforeSend
#guard !matchesChild batch ({pull with args := [300,400,4]},1) pulled
#guard !matchesChild batch (balance,2^256+4) beforeSend
#guard !matchesChild batch (pull,2) {pulled with exit := .returned (payload [2])}
#guard !matchesChild batch ({balance with method := {balance.method with
  outputs := [.scalar .bool]}},4) beforeSend

-- Check seeded, touched-only and future cells at *each* boundary. Matching
-- return bytes alone must not excuse a stale intermediate book.
def corrupt (o : Outcome) (t : World.Address) (slot : Nat) : Outcome :=
  let j := o.pending
  let a := j.ledger.state
  let current := fun u k => a.current u k + if u = t ∧ k = slot then 1 else 0
  {o with pending := {j with ledger := {j.ledger with state := {a with current}}}}

#guard !aligned batch predictions [first]
#guard !aligned batch predictions (receipts ++ [second])
#guard !aligned batch predictions [second,second]
#guard !aligned batch predictions [first,first]
#guard !aligned batch predictions [corrupt first 200 (Token.allowanceSlot 400 300),second]
#guard !aligned batch predictions [corrupt first 200 (Token.balanceSlot 500),second]
#guard !aligned batch predictions [first,corrupt second 200 (Token.balanceSlot 500)]
#guard !aligned batch predictions [first,corrupt second 200 (Token.allowanceSlot 400 300)]
#guard !aligned batch predictions [first,corrupt second 201 (Token.balanceSlot 100)]
"""


def regression():
    lines = [f"import {MODULE}", PROGRAM]
    for child, wrong_kind, wrong_flag, value in (
        ("beforeSend", ".call 0", "false", 4),
        ("sent", ".staticCall", "true", 1),
        ("afterSend", ".call 0", "false", 2),
    ):
        # The final two mutations also change the dependent frame attribute,
        # so the local consistency of those fields cannot mask a mismatch.
        frame = f"{child}.frame"
        patches = [
            f"kind := {wrong_kind}", "kind := .delegateCall", "kind := .call 1",
            f"exit := .reverted (payload [{value}])", "exit := .refused",
            "exit := .exception", "exit := .returned []", "exit := .returned (payload [0])",
            f"exit := .returned (payload [{value}] ++ [0])",
            f"frame := {{{frame} with owner := 201, codeAt := 201}}",
            f"kind := {wrong_kind}, frame := {{{frame} with readOnly := {wrong_flag}}}",
        ]
        for field in ("owner := 201", "codeAt := 201", "sender := 400", "value := 1",
                      f"readOnly := {wrong_flag}", f"data := {frame}.data.drop 1",
                      f"data := {frame}.data ++ [0]", f"data := {frame}.data.set 0 0"):
            patches.append(f"frame := {{{frame} with {field}}}")
        for patch in patches:
            obs = [f"{{{name} with {patch}}}" if name == child else name
                   for name in ("beforeSend", "sent", "afterSend")]
            lines.append(f"#guard !agreesWith [{','.join(obs)}]")
    lines.append("end FormalEVM.IR.Auto.Batch.Timed.Calls.Forecast.Transcripts")
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    lake_build.build(MODULE, stdout=subprocess.DEVNULL)
    lake_build.run(lake_build.ROOT, "env", "lean", "--trust=0", "--stdin",
                   check=True, input=regression(), text=True)

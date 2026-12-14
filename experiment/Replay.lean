import Jaune.MessageCall.Exec
import Stable
import Quotations
import TokenProofs

/- Finite, concrete calls in the pinned Jaune semantics. These checks are kept
   out of the general mathematical theorems. Use Frame.run so gas and nested
   contracts are real. Entry is after value credit at the frame boundary. -/
namespace Replay
open Jaune

abbrev Slots := List (Nat × Nat)
abbrev Event := Nat × List Nat × String
structure Contract where
  addr : Nat
  code : String
  eth : Nat
  pre : Slots
  post : Slots

structure Case where
  target : Contract
  peers : List Contract
  sender : Nat
  value : Nat
  timestamp : Nat
  input : String
  success : Bool
  output : String
  events : List Event
  isStatic : Bool

def bytes (s : String) : Option Bytes :=
  let t := s.trimAscii
  let h := (if t.startsWith "0x" then t.drop 2 else t).toString
  Hex.toBytes h

def account (c : Contract) : Option Jaune.Account := do
  let code ← bytes c.code
  let storage := c.pre.foldl (fun s p => Storage.set s p.1.toU256 p.2.toU256) Storage.empty
  return ⟨1, c.eth.toU256, storage, ⟨code.toArray⟩⟩

def entry (c : Case) : Option Frame.Running := do
  let caller := c.sender.toAddress
  let target := c.target.addr.toAddress
  let calldata ← bytes c.input
  let mut st : State := .empty
  for x in c.target :: c.peers do
    st := st.set x.addr.toAddress (← account x)
  let m : Message :=
    { context := {
      caller, recipient := target, value := c.value.toU256, calldata
      code := (st.get target).code, depthLeft := 1024, isStatic := c.isStatic
      tx := { origin := caller, gasPrice := 0, blobVersionedHashes := [], originalState := st }
      block := { (default : BlockContext) with fork := .cancun, timestamp := c.timestamp.toU256 } }
      kind := .call, codeAddress := none, target := none, gas := 1000000, stateGasGrant := 0
      transfersValue := false, disablePrecompiles := false }
  let init := m.initialCheckpoint ⟨st, .empty, .emptyWithCapacity⟩ .emptyWithCapacity
    .emptyWithCapacity .emptyWithCapacity .emptyWithCapacity
  return ⟨0, m.context, init⟩

def checkEvent (got : Log) (want : Event) : Bool :=
  got.address.toNat == want.1 && got.topics.map U256.toNat == want.2.1 &&
    some got.data == bytes want.2.2

def result (c : Case) : String :=
  match entry c with
  | none => "fixture decoding"
  | some r =>
    match Frame.run r with
    | .error _ => "frame error"
    | .ok (.halted why _) => why.render
    | .ok exit =>
      let (ok, output, finalSt) := match exit with
        | .finished o f => (true, o, f)
        | .reverted o f => (false, o, f)
        | .halted _ f => (false, [], f)
      if ok != c.success then "status" else
      if some output != bytes c.output then "output=" ++ toString (Bytes.toNat output) else
      if finalSt.substate.logs.length != c.events.length || !(List.zipWith checkEvent finalSt.substate.logs c.events).all id then "events" else
      if !(c.target :: c.peers).all (fun a =>
        let ac := finalSt.world.state.get a.addr.toAddress
        ac.balance.toNat == a.eth &&
        a.post.all (fun kv => (Storage.get ac.storage kv.1.toU256).toNat == kv.2))
        then "post-state"
      else "pass"

def passes (c : Case) : Bool := result c == "pass"

-- Require the right function result, not just a pair of identical outputs.
def returnWord (c : Case) (n : Nat) : Bool :=
  match bytes c.output with
  | some bs => bs.length == 32 && bs.toNat == n
  | none => false
end Replay

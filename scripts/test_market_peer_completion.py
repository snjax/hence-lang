"""Replay real collector, peer and settlement bytes across two DSL log layouts."""
import json
import subprocess

import market_replay as replay
from market_peer_payment import sites


MODULE = "FormalEVM.IR.Auto.ServicePeerCompletion"


def exercise(source, code, at):
    return f"""import {MODULE}
namespace FormalEVM.TestPeerCompletion
open World World.Execution IR.Auto Market.Peer

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

def raw := {json.dumps(source, ensure_ascii=False)}.toUTF8.data.toList.map UInt8.toNat
def code : EVM.Bytes := {list(code)}
def ev := ServiceCompletion.event raw DSL.Exchange.Full.imports "EthPurchase"

#guard ServiceCompletion.check raw DSL.Exchange.Full.imports code {at['tokenPaid']} {at['ethPaid']} {at['done']} {at['reply']}
#guard ServicePeerPayment.checks code {at['reject']} {at['ethPaid']} {sites(at)}
#guard ServiceCollect.check code {at['collect']} {at['perform']}
#guard ServicePayout.check code {at['reject']} {at['perform']} {at['transferGas']}

def reply (x : UInt8) : EVM.Bytes := [96,x,95,82,96,32,95,243]
structure Result where
  exit : Exit
  gas : Nat
  seen : List Observation
  logs : List EVM.Storage.Log
  lock : Nat
  balance : Nat
  deriving DecidableEq, Repr

def simulate (mode : Mode) (asset peerCode : EVM.Bytes) (gas : Nat) (direct : Bool) : Option Result :=
  let j : State :=
    {{ledger := {{state := {{current := fun _ _ => 400}}, balance := fun _ => 20,
                code := fun a => if a = 400 then asset else if a = 500 then peerCode else code}}
     warm := fun _ => true, warmSlot := fun _ _ => true}}
  let f : World.Frame := ⟨200,200,100,0,EVM.write 4 123 ++ EVM.write 32 5,gas,false⟩
  let s := ServicePeerPayment.site {sites(at)} mode
  let sold := match mode with | .input => 5 | .output n => n
  let tail := mode.stack 3 500 600 []
  let p : Process :=
    {{env := f, journal := {{j with ledger := {{j.ledger with state :=
         {{j.ledger.state with transient := fun _ _ => 1}}}}}},
     cpu := ⟨{at['collect']},sold::s.collected::tail,List.replicate 64 0⟩}}
  let actual := if direct then eval j p else
    ServiceCharge.outcome j p {at['perform']} {at['transferGas']} s.collected sold 400 tail
      (fun b => ServicePeerCompletion.outcome j b s code {at['ethPaid']} ev mode 3 500 600)
  actual.map fun o => Result.mk o.exit o.gasLeft o.observed o.pending.ledger.state.logs
    (o.pending.ledger.state.transient 200 0) (o.pending.ledger.balance 500)

def check (mode : Mode) (asset peer : EVM.Bytes) (gas : Nat) :=
  decide (simulate mode asset peer gas true = simulate mode asset peer gas false)
-- The two modes must return different values with the same peer answer.
def accepted (mode : Mode) (sold answer : Nat) :=
  match simulate mode (reply 1) (reply 9) 20000 false with
  | some r => decide (r.exit = Exit.returned (EVM.write 32 answer) ∧
      r.seen.map (fun (o : Observation) => o.frame.owner) = [400,500] ∧ r.logs = [encodeLog 200 ⟨ev,[100,sold,3]⟩] ∧
      r.balance = 23 ∧ r.lock = 0)
  | none => false

def failed (mode : Mode) (asset peer : EVM.Bytes) (gas : Nat) (exit : Exit)
    (seen : List Address) :=
  match simulate mode asset peer gas false with
  | some r => decide (r.exit = exit ∧ r.seen.map (fun (o : Observation) => o.frame.owner) = seen ∧
      r.logs = [] ∧ r.balance = 20 ∧ r.lock = 0)
  | none => false

-- Consume part of the transferred-value stipend. Both child replies
-- succeed, but the parent cannot pay for the event and must roll back.
def costly := (List.replicate 300 [95,80]).flatten ++ reply 9
def insufficient (mode : Mode) :=
  match simulate mode (reply 1) costly 9600 false with
  | some r => decide (r.seen.map Observation.exit =
      [Exit.returned (EVM.write 32 1),Exit.returned (EVM.write 32 9)])
  | none => false

#guard accepted .input 5 9
#guard accepted (.output 7) 7 7
#guard [.input,.output 7].all fun mode =>
  check mode (reply 1) (reply 9) 20000 &&
  check mode (reply 1) (reply 9) 9440 &&
  check mode (reply 1) costly 9600 && insufficient mode &&
  failed mode (reply 1) costly 9600 .exception [400,500] &&
  check mode (reply 0) [0x41] 20000 &&
  check mode (reply 1) [95,95,253] 20000 &&
  check mode (reply 1) ((reply 9).set 5 31) 20000 &&
  check mode (reply 1) [0x41] 20000 &&
  failed mode (reply 0) [0x41] 20000 (.reverted []) [400] &&
  failed mode (reply 1) ((reply 9).set 5 31) 20000 (.reverted []) [400,500] &&
  failed mode (reply 1) (reply 9) 9440 .exception [400] &&
  (simulate mode (reply 1) [0x41] 20000 false).isNone
end FormalEVM.TestPeerCompletion
"""


def main():
    replay.lake_build.build(MODULE)
    source = replay.DEFAULT.read_text()
    changed = source.replace("EthPurchase(indexed address, indexed Nat, indexed Nat)",
                             "EthPurchase(address, Nat, Nat)")
    assert source != changed
    plans = replay.market.trade_plans([source, changed])
    first, second = [replay.market.link_runtime(plan) for plan in plans]
    assert first[1]["riCollected"] != second[1]["riCollected"]
    for text, (code, labels, _) in zip((source, changed), (first, second)):
        try:
            replay.check(exercise(text, code, labels))
        except subprocess.CalledProcessError as err:
            raise AssertionError(err.stdout + err.stderr) from err
    print("Validated token and peer calls through both receipts on two DSL event layouts")


if __name__ == "__main__":
    main()

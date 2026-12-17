"""Replay Market's registry guard into both actual price routines at two fees."""

import subprocess

from market_replay import ROOT, lake_build, literal, market


PRELUDE = """
import Lean.Elab.Term
import FormalEVM.IR.Auto.ServiceRouteGuard

open FormalEVM IR.Auto World World.Execution
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

run_elab do
  if (← Lean.getEnv).contains `FormalEVM.DSL.SwapFee.read then
    throwError "route guard is specialized to one fee"

-- Compare direct execution and the extracted registry block, continuing
-- with the linked price bytes in the actual journal. The guard is held.
def simulate (code : EVM.Bytes) (entry gasPC ret : Nat) (child : EVM.Bytes)
    (gas : Nat) (direct : Bool) :=
  let j : State :=
    {ledger := {state := {current := fun _ _ => 400},
                code := fun a => if a = 400 then child else code}
     warm := fun _ => true, warmSlot := fun _ _ => true}
  let p : Process :=
    {env := ⟨200,200,100,0,[],gas,false⟩,
     journal := {j with ledger := {j.ledger with state := {j.ledger.state with transient := fun _ _ => 1}}},
     cpu := ⟨entry,[77,ret,43],[]⟩}
  let out := if direct then eval j p else
    ServiceFind.search j p gasPC 400 77 ret [43] (fun b _ => eval j b)
  out.map fun o => (o.exit,o.gasLeft,o.observed.length,o.pending.ledger.state.transient 200 0)

def response : EVM.Bytes := [96,4,95,82,96,32,95,243]

def agrees (code : EVM.Bytes) (entry gasPC ret expected : Nat) :=
  let run := simulate code entry gasPC ret
  let settled : Option (World.Exit × Nat × Nat) := (run response 10000 true).map fun (e,_,n,lock) => (e,n,lock)
  let exit (child : EVM.Bytes) : Option World.Exit := (run child 10000 true).map (·.1)
  decide (settled = some (.returned (EVM.write 32 expected),1,0)) &&
  decide (exit (response.set 5 31) = some (.reverted [])) &&
  [response, response.set 5 31, [], [95,95,253]].all fun child =>
    [50,154,260,375,10000].all fun gas => decide (run child gas true = run child gas false)
"""


def fixture(net):
    image = market.Image()
    image.emit("0 TLOAD @reject JUMPI STOP reject: DEST 0 0 REVERT")
    market.helpers(image.emit, dict(transfer=0xa9059cbb, transferFrom=0x23b872dd, factory=0x06f2bf62))
    # Enter the price routines with [x,y,n] after consuming [peer,recipient].
    image.emit("routeInput: DEST POP POP 1000 1000000 1000 @priceInput JUMP")
    image.emit("routeOutput: DEST POP POP 1000 10000 1000000 @priceOutput JUMP")
    market.price.emit(image, net=net, scale=1000, reply="done")
    image.emit("reply: DEST 0 STORE 32 0 RETURN")
    name = f"fee{net}"
    source = literal(name, "EVM.Bytes", image.link())
    deny, start, gas, first, second = (image.labels[label] for label in
                                       ("reject", "find", "factoryGas", "routeInput", "routeOutput"))
    labels = f"{deny} {start} {gas} {first} {second}"
    return source + f"""
example : ServiceFind.Certificate {name} {labels} := by
  constructor
  · constructor <;> constructor <;> decide
  · native_decide
#guard !ServiceFind.check ({name}.set {gas+1} 0xf1) {labels}
#guard !ServiceFind.check ({name}.set {start+2} 0) {labels}
#guard agrees {name} {start} {gas} {first} {1000000 * net // (1000 + net)}
#guard agrees {name} {start} {gas} {second} {1000000 * 1000 // (9 * net) + 1}
"""


if __name__ == "__main__":
    source = PRELUDE + fixture(997) + fixture(998)
    lake_build.build("FormalEVM.IR.Auto.ServiceRouteGuard", stdout=subprocess.DEVNULL)
    lake_build.run(ROOT, "env", "lean", "--trust=0", "--stdin", input=source, text=True, check=True)
    print("Market registry replay passed for input and output swaps at 997/1000 and 998/1000")

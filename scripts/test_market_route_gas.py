"""Fund all eight routed Exchange methods from PC 0 against concrete child code."""
import subprocess

import market_replay as replay
from test_market_routes import split_limits, split_routes


CHECKS = """
namespace FormalEVM.TestRouteGas
open Candidate World World.Execution IR.Auto ServiceRoutes
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

example : witness.routeFunding raw code := stages.verify.routeFunding

-- These are measured costs of tiny ABI peers, not assumptions about
-- actual token or exchange deployments. The factory answers address 500.
def reply (n : UInt8) : EVM.Bytes := [96,n,95,82,96,32,95,243]
def registry : EVM.Bytes := [97,1,244,95,82,96,32,95,243]
def dispatch (query pay : EVM.Bytes) : EVM.Bytes :=
  [0x36,96,36,0x14,96,UInt8.ofNat (7 + pay.length),0x57] ++ pay ++ [0x5b] ++ query

structure Fixture where
  factory : EVM.Bytes := registry
  reserve : EVM.Bytes := reply 20
  transfer : EVM.Bytes := reply 1
  quote : EVM.Bytes := reply 2
  payment : EVM.Bytes := reply 9
  cap : Nat := 7
  minimum : Nat := 2
  depth : Nat := 0
  lock : Nat := 0
  short : Bool := false

def abi (selector : Nat) (args : List Nat) : EVM.Bytes :=
  EVM.write 4 selector ++ args.flatMap (EVM.write 32)

def request (r : Hop) (gas : Nat) (c : Fixture := {}) : State × World.Frame :=
  let args := [5,c.cap,c.minimum,1000] ++ (if r.transfer then [600] else []) ++
    [if r.lookup then 700 else 500]
  let data := abi (IR.ServiceRoute.tag r.endpoint) (if c.short then [] else args)
  let f : World.Frame := ⟨200,200,100,0,data,gas,false⟩
  let slots := fun (a : Address) (k : Nat) =>
    if a != 200 then 0 else if k == 0 then 400 else if k == Market.Find.slot then 300 else 0
  let j : State := {
    ledger := {
      state := {current := slots, original := slots, transient := fun _ _ => c.lock}
      balance := fun a => if a == 200 then 20 else 0
      code := fun a =>
        if a == 200 then code else if a == 300 then c.factory else
        if a == 400 then dispatch c.reserve c.transfer else
        if a == 500 then dispatch c.quote c.payment else []}
    warm := fun _ => false, warmSlot := fun _ _ => false, depth := c.depth}
  (j,f)

def simulate (r : Hop) (gas : Nat) (c : Fixture := {}) : Option Outcome :=
  let (j,f) := request r gas c
  run j f

-- Probe the same runtime and call frame, including entry dispatch and
-- the token payment after any successful external reads.
def progress (r : Hop) (gas : Nat) : Bool :=
  let (j,f) := request r gas
  let (bad,_) := request r gas {transfer := [0x41]}
  Coverage.Probe.checks 1024 j f && !Coverage.Probe.checks 1 j f &&
    !Coverage.Probe.checks 1024 bad f && (run bad f).isNone

def settled (o : Outcome) (eth : Nat) :=
  o.pending.ledger.state.transient 200 0 == 0 &&
  o.pending.ledger.balance 200 == 20 - eth && o.pending.ledger.balance 500 == eth

def denied (r : Hop) (g : Nat) (c : Fixture) : Bool :=
  match simulate r g c with
  | none => false
  | some o => o.exit == .reverted [] && settled o 0 && o.pending.ledger.state.logs.isEmpty

abbrev Request := Address × Kind × EVM.Bytes × Nat

def expected (r : Hop) (sold value : Nat) : List Request :=
  let factory : Request := (300,.staticCall,abi 0x06f2bf62 [700],16)
  let quote : Request := (500,.staticCall,abi 0x59e94862 [5],38)
  let (sel,n) := if r.exact == .input then (0xad65d76d,7) else (0x0b573638,5)
  let args := [n,1000,if r.transfer then 600 else 100]
  (if r.lookup then [factory] else []) ++ (if r.exact == .input then [] else [quote]) ++
    [(400,.staticCall,abi 0x70a08231 [200],38),
     (400,.call 0,abi 0x23b872dd [100,200,sold],37),
     (500,.call value,abi sel args,37)]

def correct (r : Hop) (o : Outcome) :=
  let (sold,value,answer) := if r.exact == .input then (5,3,9) else (3,2,3)
  let ev := ServiceCompletion.event raw DSL.Exchange.Full.imports "EthPurchase"
  let actual : List Request := o.observed.map fun (x : Observation) =>
    (x.frame.owner,x.kind,x.frame.data,x.frame.gas - x.gasLeft)
  settled o value && o.exit == Exit.returned (EVM.write 32 answer) &&
    o.pending.ledger.state.logs == [encodeLog 200 ⟨ev,[100,sold,value]⟩] &&
    actual == expected r sold value &&
    o.observed.all (fun (x : Observation) => x.frame.sender == 200 && x.exit.success)

-- The calldata-size gate costs 21 and the reply costs 16. A query takes a JUMPDEST.
def metered : ServiceRouteGas.Budgets := {
  token := ⟨some (38,38),some (37,37)⟩
  factory := some (16,16)
  quote := some (38,38)
  payment := some (37,37)}

def threshold (r : Hop) (c : ServiceRouteGas.Budgets) :=
  witness.routeBudget raw code r c

-- The two DSL sources differ at equality after the reserve lookup.
def boundary (r : Hop) (g : Nat) : Bool :=
  let c : Fixture := if r.exact == .input then {minimum := 3} else {cap := 3}
  if r.limits.any (fun x => !x.second && x.strict) then denied r g c
  else (simulate r g c).any (correct r)

def checkBudget (r : Hop) : Bool := Id.run do
  let g := threshold r metered
  let unpriced := threshold r {}
  let noFactory := threshold r {metered with factory := none}
  let noQuote := threshold r {metered with quote := none}
  let noPayment := threshold r {metered with payment := none}
  let noReserve := threshold r {metered with token.query := none}
  let noTransfer := threshold r {metered with token.transfer := none}
  let some o := simulate r g | return false
  let some more := simulate r (g+1000) | return false
  let some any := simulate r unpriced | return false
  let some low := simulate r 120 | return false
  let some busy := simulate r g {lock := 1} | return false
  let some short := simulate r g {short := true} | return false
  let burn : EVM.Bytes := [95,86]
  let failure : EVM.Bytes := [95,95,253]
  return progress r g && unpriced > g && o.gasLeft > 0 && correct r o && correct r more && boundary r g &&
    more.gasLeft == o.gasLeft + 1000 &&
    correct r any && any.gasLeft + g == o.gasLeft + unpriced &&
    low.exit == .exception && low.gasLeft == 0 &&
    busy.exit == .reverted [] && busy.observed.isEmpty && busy.gasLeft + 120 == g &&
    busy.pending.ledger.state.transient 200 0 == 1 &&
    short.exit == .reverted [] && short.observed.isEmpty &&
    denied r g {depth := 1024} && denied r g {reserve := reply 0} &&
    denied r g {transfer := reply 0} && denied r g {payment := failure} &&
    denied r g {cap := 2, minimum := 4} &&
    (if r.lookup then denied r g {factory := reply 0} && denied r unpriced {factory := burn} &&
      denied r noFactory {factory := burn} else noFactory == g) &&
    (if r.exact == .output then denied r g {quote := failure} && denied r unpriced {quote := burn} &&
      denied r noQuote {quote := burn} else noQuote == g) &&
    denied r unpriced {reserve := burn} && denied r unpriced {transfer := burn} &&
    denied r noReserve {reserve := burn} && denied r noTransfer {transfer := burn} &&
    denied r noPayment {payment := burn} &&
    denied r unpriced {payment := burn} && (simulate r unpriced {payment := [0x41]}).isNone

def prices (r : Hop) :=
  let g := threshold r metered
  (g, threshold r {}, ((simulate r g).map (fun o => g-o.gasLeft)).getD 0)

#eval IO.println s!"Route gas (metered, unmetered, used) {hops.map prices}"
#guard (hops.map (fun r => (r.lookup,r.exact,r.transfer))).eraseDups.length == 8 &&
       hops.length == 8 && hops.all checkBudget
end FormalEVM.TestRouteGas
"""


def main():
    replay.lake_build.build("FormalEVM.World.CodeProbe", replay.MODULE, replay.ROUTER, replay.BOOT, *replay.REPLAY_MODULES)
    source = replay.DEFAULT.read_text()
    alternative = (split_limits(split_routes(source))
                   .replace("EthPurchase(indexed address, indexed Nat, indexed Nat)",
                            "EthPurchase(address, Nat, Nat)")
                   .replace("tokenToTokenSwapInput", "bridgeInput"))
    sources = [source, alternative]
    reports = set()
    for raw, plan in zip(sources, replay.market.trade_plans(sources), strict=True):
        code, labels, _ = replay.market.link_runtime(plan)
        text = "import FormalEVM.World.CodeProbe\n" + replay.certificate(raw, plan, code, labels) + CHECKS
        try:
            report = replay.check(text)
        except subprocess.CalledProcessError as err:
            raise AssertionError(err.stdout + err.stderr) from err
        replay.audit(report)
        row, = (line for line in report.stdout.splitlines() if line.startswith("Route gas"))
        print(row, flush=True)
        reports.add(row)
    assert len(reports) == len(sources)


if __name__ == "__main__":
    main()

"""Exercise both LP entry budgets from byte zero, including the initial deposit."""
import subprocess

import market_replay as replay


CHECKS = """
namespace FormalEVM.TestLiquidityFrame
open Candidate World World.Execution IR.Auto ServiceLiquidityEntry
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

example : witness.liquidityFunding raw code := stages.verify.liquidityFunding

def method : Branch → Method
  | .remove => .burn
  | _ => .issue

def reply (n : UInt8) : EVM.Bytes := [96,n,95,82,96,32,95,243]
def dispatch (query pay : EVM.Bytes) : EVM.Bytes :=
  [0x36,96,36,0x14,96,UInt8.ofNat (7 + pay.length),0x57] ++ pay ++ [0x5b] ++ query

structure Fixture where
  factory : EVM.Bytes := reply 200
  reserve : EVM.Bytes := reply 13
  transfer : EVM.Bytes := reply 1
  recipient : EVM.Bytes := []
  depth : Nat := 0
  lock : Nat := 0
  warm : Bool := false
  short : Bool := false
  boundary : Bool := false
  below : Bool := false

def abi (sel : Nat) (args : List Nat) : EVM.Bytes :=
  EVM.write 4 sel ++ args.flatMap (EVM.write 32)

def initial := witness.lpLayout.minimum
def shares (b : Branch) := if b == .seed then 0 else 13
def value (b : Branch) : Nat := if b == .seed then initial else if b == .add then 7 else 0

def request (b : Branch) (gas : Nat) (c : Fixture := {}) : State × World.Frame :=
  let args := if b == .remove then [7,if c.boundary then 7 else 6,1,1000] else
    [1,if c.boundary then 8 else 9,1000]
  let data := abi (IR.ServiceRoute.tag ((method b).endpoint witness.issueName witness.burnName))
    (if c.short then [] else args)
  let paid := value b - (if c.below then 1 else 0)
  let f : World.Frame := ⟨200,200,100,paid,data,gas,false⟩
  let slots := fun (a : Address) (k : Nat) =>
    if a != 200 then 0 else if k == 0 then 400 else if k == Exchange.factorySlot then 300 else
    if k == 1 || k == LP.units 100 then shares b else 0
  let j : State := {
    ledger := {
      state := {current := slots, original := slots, transient := fun _ _ => c.lock}
      balance := fun a => if a == 200 then paid + shares b else 0
      code := fun a => if a == 200 then code else if a == 300 then c.factory else
        if a == 400 then dispatch c.reserve c.transfer else if a == 100 then c.recipient else []}
    warm := fun _ => c.warm, warmSlot := fun _ _ => c.warm, depth := c.depth}
  (j,f)

def simulate (b : Branch) (gas : Nat) (c : Fixture := {}) : Option Outcome :=
  let (j,f) := request b gas c
  run j f

-- Probe the same runtime and call frame, including entry dispatch and
-- the token payment after any successful external reads.
def progress (b : Branch) (gas : Nat) : Bool :=
  let (j,f) := request b gas
  let (bad,_) := request b gas {transfer := [0x41]}
  Coverage.Probe.checks 1024 j f && !Coverage.Probe.checks 1 j f &&
    !Coverage.Probe.checks 1024 bad f && (run bad f).isNone

def settled (o : Outcome) (units pool user : Nat) :=
  let s := o.pending.ledger.state
  s.transient 200 0 == 0 && s.current 200 1 == units && s.current 200 (LP.units 100) == units &&
    o.pending.ledger.balance 200 == pool && o.pending.ledger.balance 100 == user

-- A refused call at the depth limit never enters a child. A later failure
-- rolls back both writes but keeps all observations of entered children.
def denied (b : Branch) (g entered : Nat) (c : Fixture) : Bool :=
  match simulate b g c with
  | none => false
  | some o => o.exit == .reverted [] && o.observed.length == entered &&
    o.pending.ledger.state.logs.isEmpty &&
    settled o (shares b) (value b + shares b - (if c.below then 1 else 0)) 0

abbrev Request := Address × Kind × EVM.Bytes × Nat

def expected (b : Branch) (tokens : Nat) : List Request :=
  let first : Request := if b == .seed then (300,.staticCall,abi 0x06f2bf62 [400],16) else
    (400,.staticCall,abi 0x70a08231 [200],38)
  if b == .remove then
    [first,(100,.call 7,[],0),(400,.call 0,abi 0xa9059cbb [100,tokens],37)]
  else [first,(400,.call 0,abi 0x23b872dd [100,200,tokens],37)]

def correct (b : Branch) (o : Outcome) :=
  let burn := b == .remove
  let delta := if b == .seed then initial else 7
  let tokens := if b == .seed then 9 else if burn then 7 else 8
  let post := if burn then 6 else shares b + delta
  let event := if burn then "RemoveLiquidity" else "AddLiquidity"
  let ev := ServiceCompletion.event raw DSL.Exchange.Full.imports event
  let shareArgs := if burn then [100,0,delta] else [0,100,delta]
  let ret := EVM.write 32 delta ++ (if burn then EVM.write 32 tokens else [])
  let actual : List Request := o.observed.map fun (x : Observation) =>
    (x.frame.owner,x.kind,x.frame.data,x.frame.gas - x.gasLeft)
  settled o post post (if burn then 7 else 0) && o.exit == Exit.returned ret &&
    o.pending.ledger.state.logs == [encodeLog 200 ⟨ev,[100,delta,tokens]⟩,
      encodeLog 200 ⟨ServiceLiquidityLogs.transfer,shareArgs⟩] &&
    actual == expected b tokens &&
    o.observed.all (fun (x : Observation) => x.frame.sender == 200 && x.exit.success)

-- Verify child costs in the actual trace. Only the seed uses the factory.
def token : ServiceSwapGas.Limits := ⟨some (38,38),some (37,37)⟩
def factory : ServiceQuotes.ChildBudget := some (16,16)
def threshold (b : Branch) (t := token) (f := factory) :=
  witness.liquidityBudget raw code (method b) t f

def checkBudget (b : Branch) : Bool := Id.run do
  let g := threshold b
  let unpriced := threshold b {} none
  let some o := simulate b g | return false
  let some warm := simulate b g {warm := true} | return false
  let some more := simulate b (g+1000) | return false
  let some any := simulate b unpriced | return false
  let some low := simulate b 120 | return false
  let some busy := simulate b g {lock := 1} | return false
  let some short := simulate b g {short := true} | return false
  let calls := if b == .remove then 3 else 2
  let exhaust : EVM.Bytes := [95,86]
  let failed : EVM.Bytes := [95,95,253]
  return progress b g && unpriced > g && o.gasLeft > 0 && correct b o && correct b warm && warm.gasLeft > o.gasLeft &&
    correct b more && more.gasLeft == o.gasLeft + 1000 &&
    correct b any && any.gasLeft + g == o.gasLeft + unpriced &&
    low.exit == .exception && low.gasLeft == 0 &&
    busy.exit == .reverted [] && busy.observed.isEmpty && busy.gasLeft + 120 == g &&
    busy.pending.ledger.state.transient 200 0 == 1 &&
    short.exit == .reverted [] && short.observed.isEmpty &&
    denied b g 0 {depth := 1024} && denied b g calls {transfer := reply 0} &&
    denied b unpriced calls {transfer := exhaust} &&
    denied b (threshold b {token with transfer := none}) calls {transfer := exhaust} &&
    (simulate b unpriced {transfer := [0x41]}).isNone &&
    (if b == .seed then denied b g 0 {below := true} && denied b g 1 {factory := reply 0} &&
      denied b (threshold b token none) 1 {factory := exhaust}
    else denied b g 1 {reserve := failed} &&
      denied b (threshold b {token with query := none}) 1 {reserve := exhaust} &&
      (if STRICT then denied b g 1 {boundary := true}
       else (simulate b g {boundary := true}).any (correct b))) &&
    (b != .remove || (threshold b token none == g && denied b g 2 {recipient := failed}))

def prices (b : Branch) :=
  let g := threshold b
  (g, threshold b {} none, ((simulate b g).map (fun o => g-o.gasLeft)).getD 0)

def branches : List Branch := [.seed,.add,.remove]
#eval IO.println s!"LP gas (metered, unmetered, used) {branches.map prices}"
#guard initial == MINIMUM && branches.all checkBudget
end FormalEVM.TestLiquidityFrame
"""


def variant(source):
    return (source.replace("addLiquidity", "contribute")
            .replace("removeLiquidity", "redeem")
            .replace("msg.value >= 1000000000", "msg.value > 15")
            .replace("amount <= maxTokens", "amount < maxTokens")
            .replace("eth >= minEth && tokens", "eth > minEth && tokens")
            .replace("Liquidity(indexed address, indexed Nat, indexed Nat)",
                     "Liquidity(address, Nat, Nat)"))


def main():
    replay.lake_build.build("FormalEVM.World.CodeProbe", replay.MODULE, replay.ROUTER, replay.BOOT, *replay.REPLAY_MODULES)
    source = replay.DEFAULT.read_text()
    sources = [source, variant(source)]
    reports = set()
    plans = replay.market.trade_plans(sources)
    for raw, plan, minimum in zip(sources, plans, (1000000000, 16), strict=True):
        code, labels, _ = replay.market.link_runtime(plan)
        probes = CHECKS.replace("MINIMUM", str(minimum)).replace("STRICT", str(raw != source).lower())
        text = "import FormalEVM.World.CodeProbe\n" + replay.certificate(raw, plan, code, labels) + probes
        try:
            report = replay.check(text)
        except subprocess.CalledProcessError as err:
            raise AssertionError(err.stdout + err.stderr) from err
        replay.audit(report)
        row, = (line for line in report.stdout.splitlines() if line.startswith("LP gas"))
        print(row, flush=True)
        reports.add(row)
    assert len(reports) == len(sources)


if __name__ == "__main__":
    main()

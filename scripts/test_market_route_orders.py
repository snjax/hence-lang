"""Check receipt admission, preflight prices and settlement for all eight Market routes."""
from pathlib import Path
from tempfile import TemporaryDirectory

import lake_build
import service_receipts
import verify_market
import verify_market_history as market


MODULE = "Hence.Market.RouteInputProgress"

CONTROLS = r"""
namespace Hence.Request
open IR.Auto IR.Auto.Batch IR.Auto.ServiceReplay Market.Replay World World.Execution
open Market.Route.Trade

namespace Callback

-- A jump over a rejecting arm must land on an actual JUMPDEST.
-- Changing byte 6 to PUSH4 places the same apparent target inside data.
def probe (c : Bytes) (n : Nat) (x : Address) : Bool :=
  let k : State := {ledger := {state := {}, code := fun _ => c}}
  Market.Exact.paymentTarget (writeTransient k x 0 n) x

def valid : Bytes := [0x5f,0x5c,0x60,7,0x57,0xf1,0x00,0x5b,0x5f,0x5f,0xfd]
def data : Bytes := valid.set 6 0x63

#guard Market.Exact.rejectsCallback valid
#guard !Market.Exact.rejectsCallback data
#guard !probe valid 0 100
#guard probe valid 1 100
#guard probe valid 2 100
#guard !probe valid 1 1
#guard !probe data 1 100
#guard !probe (valid.set 4 0x56) 1 100
#guard !probe (valid.set 10 0x00) 1 100
#guard probe [] 0 100

def refund (gas : Nat) : Option (Exit × Nat × Nat) :=
  let src : Address := 100
  let peer : Address := 200
  let j : State := {ledger := {state := {}, code := fun _ => valid, balance := fun _ => 100000}}
  let p := Execution.start (writeTransient j src 0 1) ⟨peer,peer,src,100,[],100000,false⟩
  (run (Send.entry p src 5) {(Send.child p src 5) with gas}).map fun o =>
    (o.exit, o.gasLeft, o.observed.length)

#guard refund 119 == some (.exception,0,0)
#guard refund 120 == some (.reverted [],0,0)
#guard refund 2300 == some (.reverted [],2180,0)

end Callback

-- Use the same premise available at every covered Market prefix.
example {owner : Address} {k : State} (h : Next.Routes accountBook owner k) :
    Next.RouteOrders accountBook tokenSites owner k := Next.routeOrders h

private def check (k : State) (i : Request) :=
  Next.checkRouteOrder registry accountBook tokenSites i.frame.owner k i

private def verify (test : Bool) (detail : String) : Except String Unit :=
  unless test do throw detail

-- Pin the scheduler to the static rule, including its validated fallback.
-- A successful replay alone must not count as static coverage.
example (k : State) (i : Request)
    (planned : ServiceRoots.inPlan plan i = true)
    (pool : ServiceRoots.inPlan serviceRoots i = true) :
    Next.checkStep accountBook serviceRoots plan k i =
      Next.checkNextWith (Next.registryHint serviceRoots k i.frame)
        serviceRoots accountBook i.frame.owner k i := by
  simp only [Next.checkStep,planned,pool,↓reduceIte,Bool.true_and]

private def admitted (k : State) (i : Request) :=
  Next.checkRouteInput (Next.registryHint serviceRoots k i.frame)
    serviceRoots accountBook i.frame.owner k i

-- A direct order supplies its own peer address. Token orders use the
-- immutable registry or a checked getter over one storage slot.
private def admission (k : State) (i : Request) (kind : Market.Route.Kind) (p : Path) :
    Except String Unit := do
  let owner := i.frame.owner
  let other := {registry with poolA := registry.poolB, poolB := registry.poolA}
  verify (Next.checkRouteInput other serviceRoots accountBook owner k i == (kind.market == .exchange))
    "wrong registry"
  let without := serviceRoots.filter (·.target != p.peer)
  verify (!Next.checkRouteInput registry without accountBook owner k i) "unaudited peer"
  let change := fun (addr : Address) (bs : Bytes) =>
    {k with ledger.code := fun t => if t == addr then bs else k.ledger.code t}
  verify (!admitted (change p.peer []) i && !admitted (change p.target Market.code) i &&
    !admitted (change p.source Market.code) i) "unchecked code"
  let full := {k with ledger.balance := fun t =>
    if t == p.peer then EVM.modulus - k.ledger.balance owner else k.ledger.balance t}
  verify (!admitted full i) "possible balance overflow"
  if kind.exact == .output then
    let corrupt := change owner (Market.code.set 4 0x56)
    verify (!admitted corrupt i) "unchecked refund target"
  let low := {i with frame.gas := 0}
  let some ([q],_) := driveJournal k [low] | throw "unsupported empty budget"
  verify (admitted k low && q.receipt.exit == .exception && q.receipt.observed.isEmpty)
    "empty budget"
  if kind.market == .token then
    let swapped : Registry.Config := ⟨registry.tokenB,registry.tokenA,registry.poolB,registry.poolA⟩
    verify (admitted (change site4.target swapped.runtime) i) "reordered immutable registry"
    let getter := change site4.target [0x60,4,0x35,0x54,0x5f,0x52,0x60,32,0x5f,0xf3]
    let load := fun (answer : Nat) => {getter with ledger.state.current := fun t slot =>
      if t == site4.target && slot == p.target.val then answer else k.ledger.state.current t slot}
    let linked := load p.peer.val
    let some ([q],_) := driveJournal linked [i] | throw "unsupported storage getter"
    verify (admitted linked i && q.receipt.exit.success && !admitted (load 0) i &&
      !admitted (load (p.peer.val + 2^160)) i) "storage getter"
    verify (Next.checkStep accountBook serviceRoots plan (load 0) i)
      "unsupported lookup must fall back to replay"

private def collection (k : State) (i : Request) (kind : Market.Route.Kind)
    (p : Path) (a : Fill) : Except String Unit := do
  let f := i.frame
  let approval := Token.allowanceSlot f.sender.val f.owner.val
  let balance := Token.balanceSlot f.sender.val
  for (slot,v) in [(approval,a.sold-1),(approval,a.sold),(approval,EVM.modulus-1),(balance,a.sold-1)] do
    let m := {k with ledger.state.current := fun t s =>
      if t == p.source && s == slot then v else k.ledger.state.current t s}
    let some ([q],b) := driveJournal m [i] | throw "unsupported collection"
    let expected := if v < a.sold then Exit.reverted [] else .returned (EVM.write 32 a.result)
    let allowance := if v == a.sold then 0 else Market.Direct.Sell.allowance m f p.source
    verify (check m i && (Next.routeFill registry m i kind).isSome == (v >= a.sold) &&
      q.receipt.exit == expected && Market.Direct.Sell.allowance b f p.source == allowance)
      s!"collection slot {slot} amount {v}"
    if v < a.sold then
      let some c := q.receipt.observed.getLast? | throw "missing collection"
      let .reverted data := c.exit | throw "expected a token error"
      verify (data.length == 100) "missing token error payload"
      let altered := {q.receipt with observed :=
        q.receipt.observed.dropLast ++ [{c with exit := .reverted []}]}
      verify (!decide (Next.OrderForecast.Trace (Next.routePrediction registry m i kind) altered))
        "truncated token error passed"

  -- Emptying the peer makes an exact-input order fail after collection
  -- and an exact-output order fail at the quote before collection.
  let dry := {k with ledger.state.current := fun t s =>
    if t == p.target && s == Token.balanceSlot p.peer.val then 0 else k.ledger.state.current t s}
  let some ([q],_) := driveJournal dry [i] | throw "unsupported empty peer"
  let count := if kind.exact == .input then 5 else 3
  verify (check dry i && (Next.routeFill registry dry i kind).isNone &&
    q.receipt.exit == .reverted [] && q.receipt.observed.length == count) "empty peer"

private def mutations (k : State) (i : Request) (kind : Market.Route.Kind)
    (p : Path) (a : Fill) (o : Outcome) : Except String Unit := do
  let f := i.frame
  let other := {registry with poolA := registry.poolB, poolB := registry.poolA}
  verify (Next.checkRouteOrder other accountBook tokenSites f.owner k i == (kind.market == .exchange))
    "registry linkage"
  if kind.market == .token then
    let m := {k with ledger.code := fun t => if t == site4.target then other.runtime else k.ledger.code t}
    let some ([q],_) := driveJournal m [i] | throw "unsupported swapped registry"
    verify (!check m i && Next.checkRouteOrder other accountBook tokenSites f.owner m i &&
      q.receipt.exit == .reverted [] && q.receipt.observed.length == 1) "swapped registry"
  verify (!check k {i with keep := false} && !check k {i with frame.readOnly := true} &&
    !Next.checkRouteOrder registry accountBook [p.source] f.owner k i) "admission"
  for addr in [p.source,p.peer,p.target] do
    let m := {k with ledger.code := fun t => if t == addr then [] else k.ledger.code t}
    verify (!check m i) "accepted missing bytecode"
  let post := Delivered k i p a
  let bad := {o with pending.ledger.state.logs := []}
  let wrong := {o with exit := .returned (EVM.write 32 (a.result + 1))}
  let eth := {o with pending.ledger.balance := fun t =>
    o.pending.ledger.balance t + if t == p.peer then 1 else 0}
  verify (!decide (post bad) && !decide (post wrong) && !decide (post eth)) "settlement mutation"

private def archived (k : State) (i : Request) (o : Outcome) (t : ValueReplay.Transaction) :
    Except String Unit := do
  let b := i.settle k o
  verify (o.exit == t.result && i.used o b == t.used && b.ledger.state.logs == t.logs &&
    t.balances.all (fun (x,n) => b.ledger.balance x == n)) "historical receipt differs"
  verify (o.observed.length == t.children.length) "child count"
  for c in o.observed, want in t.children do
    verify (ValueReplay.child c (if c.frame.sender == i.frame.owner then 1 else 2) == want)
      "historical child receipt differs"

-- Reduce the outer budget using one or two EIP-150 forwarding steps.
-- Check which frame actually failed, not just whether the order declined.
private def starve (k : State) (i : Request) (kind : Market.Route.Kind)
    (p : Path) (o : Outcome) : Except String Unit := do
  for (c,n) in o.observed.zipIdx do
    let depth := if c.frame.sender == p.peer then 2 else 1
    let delta := (c.gasLeft + 8) * 64^depth / 63^depth
    let low := {i with frame.gas := i.frame.gas - delta}
    let some ([q],_) := driveJournal k [low] | throw "unsupported gas control"
    let y := q.receipt
    verify (!check k low) s!"budget accepted at child {n}"
    verify (admitted k low) s!"progress at exhausted child {n}"
    if kind.exact == .output && n == 6 then
      -- The quote already warmed the token. This 273-gas balance query
      -- fits the ETH stipend. At this budget the CALL itself cannot start.
      verify (c.frame.gas - c.gasLeft == 273 && y.exit == .exception &&
        y.observed.length == 5) "missing payment entered"
    else
      verify ((y.observed[n]?).map (·.exit) == some .exception &&
        y.exit == (if n == 0 then .exception else .reverted []))
        s!"did not exhaust the intended child {n}"

private def routes : Except String Unit := do
  let some xs := workload | throw "missing workload"
  let txs := trace.drop plan.length
  verify (xs.length == 168 && txs.length == xs.length) "mixed history length"
  let mut k := launched
  let mut selectors := []
  let mut refused := 0
  let mut late := 0
  let mut gasCases := 0
  let mut admissions := 0
  for (i,n) in xs.zipIdx, t in txs do
    let some ([q],b) := driveJournal k [i] | throw s!"unsupported mixed step {n}"
    if let some (.routed kind) := Next.routeRow i.frame then
      let p := path registry (i.credit k) i.frame kind
      verify (admitted k i) s!"route progress {n}"
      let next := Next.checkStep accountBook serviceRoots plan k
      verify (next i && !next {i with frame.codeAt := site4.target}) s!"schedule step {n}"
      admissions := admissions + 1
      verify (!Coverage.Suffix.checks 1 (i.credit k) i.frame) "one instruction unexpectedly enough"
      if q.receipt.exit.success then admission k i kind p
      let o := q.receipt
      let want := Next.routePrediction registry k i kind
      verify (check k i && decide (Next.OrderForecast.Trace want o)) s!"unconfirmed route {n}"
      archived k i o t
      if [129,130,137,138].contains n then
        starve k i kind p o
        gasCases := gasCases + o.observed.length
      match want.fill with
      | some a =>
        verify (decide (Delivered k i p a o) &&
          (if kind.exact == .input then a.sold else a.bought) == 10^15 &&
          (if kind.exact == .input then a.bought else a.sold) == a.result) s!"fill {n}"
        -- Replay the peer call with one wei more or less. Overpayment
        -- triggers a refund against the source pool's held gate.
        if kind.exact == .output then
          let some paid := o.observed.find? (fun c => c.frame.value != 0) | throw "no child payment"
          verify (paid.frame.value == a.ether && paid.frame.owner == p.peer &&
            paid.frame.sender == i.frame.owner) "wrong charged frame"
          let parent := i.frame.owner
          let src := writeTransient (i.credit k) parent 0 1
          let proc := Execution.start src i.frame
          let pay := fun n => run (PeerCall.entry proc p.peer n) {paid.frame with value := n}
          let some equal := pay a.ether | throw "undefined payment"
          let some extra := pay (a.ether + 1) | throw "undefined extra"
          let some short := pay (a.ether - 1) | throw "undefined short"
          verify (equal.exit.success && equal.observed.length == 2 &&
            short.exit == .reverted [] && short.observed.length == 1 &&
            extra.exit == .reverted [] && extra.observed.length == 2) "off-by-one settlement"
          let some refund := extra.observed.getLast? | throw "missing refund"
          verify (refund.frame.owner == parent && refund.frame.gas == 2300 &&
            refund.frame.value == 1 && refund.exit == .reverted [] && refund.gasLeft == 2180)
            "expected a locked refund"
        selectors := kind :: selectors
        if n == 130 || n == 138 then collection k i kind p a
        if n == 130 || n == 154 then mutations k i kind p a o
      | none =>
        refused := refused + 1
        verify (o.exit == .reverted [] &&
          Market.Direct.Sell.allowance b i.frame p.source ==
            Market.Direct.Sell.allowance k i.frame p.source &&
          [(i.frame.sender,p.source),(i.frame.owner,p.source),(p.peer,p.target),(p.recipient,p.target)].all
            (fun (h,x) => TokenPeers.reserve b h x == TokenPeers.reserve k h x))
          s!"rollback {n}"
        if o.observed.any (fun c => c.frame.value != 0) then late := late + 1
    k := b
  verify (selectors.length == 8 && selectors.eraseDups.length == 8 &&
    refused == 25 && late == 4 && gasCases == 23 && admissions == 33) "route coverage"

#eval show IO Unit from do
  match routes with
  | .error message => throw (IO.userError message)
  | .ok _ => IO.println "8 routed fills, 25 reverts including 4 late, 23 gas controls, 33 static schedule admissions"

end Hence.Request
"""


def main():
    root = service_receipts.ROOT
    lake_build.build(*market.MODULES, MODULE)
    files = verify_market.emit(root / "examples/historical")
    directory = root / "bench/results/v1-market/replay"
    pairs = service_receipts.read_images(files, directory)
    replay = service_receipts.Replay(directory, market.ROLES, "Market", pairs)
    data, _ = market.request(files, pairs, replay)
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "Routes.lean"
        path.write_text(f"import {MODULE}\n" + data + CONTROLS)
        lake_build.run(root, "env", "lean", "--trust=0", path, check=True)


if __name__ == "__main__":
    main()

"""python3 -B scripts/test_market_factory_history.py

Replay a private Cancun chain with two token deployments, a real Market
factory, two CREATE + setup calls and ten ordinary requests. A zero gas
price keeps the deployment phase within AtomicFactory's funded model.
The test compares finite observations and applies the deployed system
certificate to the requests extracted from those same transactions.
"""
import os
from pathlib import Path
from tempfile import TemporaryDirectory

import auto_entry
import lake_build
import value_replay
import verify_atomic_factory as factory
from bench import anvil_history, toolchain
from test_atomic_factory import (
    ROOT, build, chain, check_gas_schedule, child_address, hexfile, intrinsic, raw, word,
)

MODULES = ("Hence.IR.Auto.AtomicFactory", "Hence.IR.Auto.FactoryLink",
           "Hence.IR.Auto.Batch.FundedInputs", "Hence.Market.NextSeries",
           "Hence.Market.RouteOrderProgress", "Hence.Market.FactoryInputs")
LIMIT = 1_000_000


def inputs(rpc):
    check_gas_schedule(rpc)
    sender = value_replay.account(rpc.call("eth_accounts")[0])
    rpc.call("anvil_setNextBlockBaseFeePerGas", "0x0")
    market = hexfile(ROOT / "backend/market.creation.hex")
    exchange = hexfile(ROOT / "backend/market.runtime.hex")
    boot, code = build(market, compact=True)
    token = hexfile(ROOT / "backend/token.creation.hex")
    images = [hexfile(ROOT / "backend/token.runtime.hex"), code]

    def data(method, *args):
        return bytes.fromhex(rpc.keccak(method.encode())[2:10]) + b"".join(map(word, args))

    def send(payload, target=None, value=0, success=True):
        tx = {"from": sender, "gas": hex(LIMIT), "gasPrice": "0x0", "data": raw(payload)}
        if target:
            tx.update(to=target, value=hex(value))
        receipt = rpc.send(tx)
        trace = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
        row = anvil_history.frame(trace, detailed=True)
        assert int(receipt["effectiveGasPrice"], 16) == 0
        assert (receipt["status"] == "0x1") == success == (row["error"] is None)
        assert row["input"] == raw(payload) and row["from"] == sender and row["value"] == value
        assert row["to"] == (target or receipt["contractAddress"])
        return row, receipt

    launches = [send(b) for b in (token, token, boot)]
    a, b, reg = [value_replay.account(row["to"]) for row, _ in launches]
    pools = [value_replay.account(child_address(rpc, reg, n)) for n in (1, 2)]
    accounts = {sender, a, b, reg, *pools}
    initial = anvil_history.balances(rpc.call, accounts, "0x0")

    def encode(pair, deploy=None):
        row, receipt = pair
        if deploy is not None:
            assert row["output"] == raw(images[deploy])
            row.update(input="0x", output="runtime")
        block = receipt["blockNumber"]
        row.update(timestamp=int(rpc.call("eth_getBlockByNumber", block, False)["timestamp"], 16),
                   balances=anvil_history.balances(rpc.call, accounts, block),
                   ok=receipt["status"] == "0x1", gasLimit=LIMIT, effectiveGasPrice=0,
                   logs=[{k: log[k] for k in ("address", "topics", "data")} for log in receipt["logs"]])
        return value_replay.transaction(row, deploy, accounts, int(receipt["gasUsed"], 16))[0]

    deployed = [encode(pair, index) for pair, index in zip(launches, [0, 0, 1], strict=True)]

    def mapping(owner, slot):
        return int(rpc.keccak(word(int(owner, 16)) + word(slot)), 16)

    # Both registry pointers, pool configuration, LP supply and owner balance,
    # token reserves, owner balances and transferFrom allowances.
    watched = []
    for asset, pool in zip((a, b), pools, strict=True):
        watched.extend([(reg, int(asset, 16)), (pool, 0), (pool, 3 << 159), (pool, 1),
                        (pool, 2 + int(sender, 16)), (asset, mapping(pool, 0)), (asset, mapping(sender, 0)),
                        (asset, mapping(pool, mapping(sender, 1)))])

    def slots(block):
        return [int(rpc.call("eth_getStorageAt", x, hex(key), block), 16) for x, key in watched]

    rows, storage = [], []
    for asset, pool in zip((a, b), pools, strict=True):
        payload = data("createExchange(address)", int(asset, 16))
        row, receipt = send(payload, reg)
        storage.append(slots(receipt["blockNumber"]))
        created, setup = row["children"]
        assert created["to"] == setup["to"] == pool and row["output"] == raw(word(int(pool, 16)))
        assert created["input"] == raw(market) and created["output"] == raw(exchange)
        assert setup["input"] == raw(data("setup(address)", int(asset, 16))) and setup["output"] == "0x"
        assert not receipt["logs"]
        assert all(c["from"] == reg and not c["value"] and not c["children"] and not c["error"]
                   for c in row["children"])
        used = int(receipt["gasUsed"], 16)
        children = [dict(op=c["type"], gas=c["gas"], used=c["gasUsed"], error=c["error"])
                    for c in row["children"]]
        tx = {"from": sender, "to": reg, "gas": LIMIT, "data": row["input"]}
        rows.append(factory.row(dict(tx=tx, output=row["output"], success=True, used=used, children=children,
                                     frame=LIMIT-intrinsic(payload), frameUsed=used-intrinsic(payload)),
                                factory.quantity(reg, 160)))

    deadline = 2**64
    x, y = pools
    routed = "(uint256,uint256,uint256,uint256,address)"
    activity = []
    for asset, pool, units in [(a, x, 10**20), (b, y, 2*10**20)]:
        activity.append(send(data("approve(address,uint256)", int(pool, 16), 2**256-1), asset))
        activity.append(send(data("addLiquidity(uint256,uint256,uint256)", 1, units, deadline), pool, 10**18))
    activity.extend([
        send(data("tokenToTokenSwapInput"+routed, 10**15, 1, 1, deadline, int(b, 16)), x),
        send(data("tokenToTokenSwapOutput"+routed, 10**15, 10**18, 10**18, deadline, int(a, 16)), y),
        send(data("tokenToTokenSwapInput"+routed, 10**15, 10**22, 1, deadline, int(b, 16)), x, success=False),
        send(data("ethToTokenSwapInput(uint256,uint256)", 1, deadline), y, 10**15),
        send(data("tokenToEthSwapInput(uint256,uint256,uint256)", 10**15, 1, deadline), x),
        send(data("setup(address)", int(b, 16)), x, success=False),
    ])
    storage.extend(slots(receipt["blockNumber"]) for _, receipt in activity)
    sites, _ = auto_entry.factory(code, 0x06f2bf62, 0x1648f38e)
    pc, price = sites["create"]
    return "".join(f"import {module}\n" for module in MODULES) + f"""
namespace Hence.Request
open IR.Auto IR.Auto.Batch IR.Auto.ServiceReplay Market.Replay World World.Execution Proof
set_option maxRecDepth 160000
set_option maxHeartbeats 80000000
{factory.market.literal("factoryBoot", "EVM.Bytes", boot)}
{factory.market.literal("image1", "EVM.Bytes", code)}
{factory.market.literal("tokenBoot", "EVM.Bytes", token)}
{factory.market.literal("image0", "EVM.Bytes", images[0])}
{factory.market.literal("poolImage", "EVM.Bytes", exchange)}
def creator : Address := {sender}
def factorySite : Address := {reg}
def factoryEntry : FactoryEntry.Site := ⟨{pc},{price}⟩
def tokenSites : List Address := [{a},{b}]
def pools : List Address := [{x},{y}]
def initial : ValueReplay.Balances := {value_replay.balances(initial)}
def launches : List ValueReplay.Transaction := [{", ".join(deployed)}]
def registrations : List AtomicFactory.Row := [{", ".join(rows)}]
def storage : List (List Nat) := {storage}
def activity : List ValueReplay.Transaction := [{", ".join(map(encode, activity))}]
"""


CHECKS = r"""
private def expect (ok : Bool) (msg : String) : Except String Unit :=
  unless ok do throw msg

def liveNet : AtomicFactory.Network :=
  ⟨DSL.AtomicFactory.market,factorySite,image1,Market.code,0,Exchange.factorySlot⟩
def images : ValueReplay.Images := [(tokenBoot,image0),(factoryBoot,image1)]
def accounts := initial.map Prod.fst
def accountBook := 0 :: accounts.map (·.val)
def keys := tokenSites.map (·.val)
def lpSlots := [0,1,Exchange.factorySlot] ++ accountBook.map LP.units ++
  (AddressBook.pairs accountBook).map (fun (a,b) => LP.limit a b)
def tokenSlots := (AddressBook.cells accountBook).map Token.Cell.slot

-- Finite checks on the book, including the first pool through the second publication.
private def samples (j k : State) : Bool :=
  let a := j.ledger
  let b := k.ledger
  let same := fun x keys => List.all keys (fun slot => a.state.current x slot == b.state.current x slot)
  accounts.all (fun x => a.balance x == b.balance x && a.code x == b.code x && a.nonce x == b.nonce x) &&
    pools.all (fun x => same x lpSlots) && tokenSites.all (fun x => same x tokenSlots) &&
    same factorySite keys

private def onChain (j : State) (n : Nat) : Bool :=
  let read := j.ledger.state.current
  let actual := (tokenSites.zip pools).flatMap fun (t,x) =>
    [read factorySite t.val, read x 0, read x Exchange.factorySlot, read x 1, read x (LP.units creator.val),
     read t (Token.balanceSlot x.val), read t (Token.balanceSlot creator.val),
     read t (Token.allowanceSlot creator.val x.val)]
  storage[n]? == some actual

private def activated : Except String State := do
  expect (tokenBoot == Token.init && image0 == Token.code && poolImage == Market.code) "deployed images"
  let mut j : State := {ledger := {state := {}, balance := fun a => (initial.lookup a).getD 0}}
  for t in launches, n in [:launches.length] do
    expect (t.sender == creator && t.target == EVM.Create.address creator n) "deployment address"
    let (k,_) ← ValueReplay.checkTx images accounts j t
    j := k
  let mut s : AtomicFactory.Snapshot := {state:=j}
  expect (AtomicFactory.agrees liveNet keys s && !Coverage.accepts image1 &&
    image1.drop (image1.length - Market.init.length) == Market.init) "factory deployment"
  let step := AtomicFactory.advance liveNet Market.init keys
  expect (registrations.length == 2 && pools.length == 2 && tokenSites.length == 2) "publication count"
  for r in registrations, token in tokenSites, pool in pools do
    let some i := AtomicFactory.request factorySite r | throw "registration"
    let p := FactoryEntry.childSite image1 Market.init factoryEntry (i.credit s.state) i.frame token.val
    let post := FactoryPublication.successFor Market.code p token
    let some next := step s r | throw "CREATE + setup receipt"
    expect (CreateBoot.destination p == pool && CreateBoot.admissible p && !Calls.precompile pool &&
      p.journal.ledger.state.transient pool 0 == 0 && p.env.owner == factorySite &&
      token.val != 0 && factorySite.val != 0 && samples post next.state &&
      onChain next.state s.pools.length) "publication state"
    expect ((step s {r with used := r.used+1}).isNone) "accepted altered registration gas"
    s := next
  j := s.state
  for t in tokenSites, x in pools do
    let st := project j x
    expect (j.ledger.code t == Token.code && st.current 0 == t.val &&
      st.current Exchange.factorySlot == factorySite.val && st.current 1 == 0 &&
      (lpSlots.drop 3).all (fun slot => st.current slot == 0)) "seeded pool"
    let key := LP.units creator.val
    let dirty := patch j x {st with current := fun slot => if slot == key then 1 else st.current slot}
    expect (!samples j dirty && !onChain dirty (registrations.length - 1)) "ignored dirty LP balance"
  return j

-- Items describe installed code and projected storage for replay only.
-- The factory stays in the ledger and outside the set of trading roots.
private def site (j : State) (addr : Address) (init : EVM.Bytes) (limit paid : Nat) : Bundle.Item :=
  ⟨addr,init,j.ledger.code addr,limit,paid,project j addr,[]⟩

private def history : Except String Unit := do
  let j ← activated
  let roots := (pools.zip registrations).map fun (x,r) =>
    site j x Market.init ((r.created.map (·.gas)).getD 0) ((r.created.map (·.used)).getD 0)
  let plan := (launches.take 2).map (fun t => site j t.target Token.init t.limit t.used) ++ roots
  let some xs := FundedInputs.requests activity | throw "transaction envelope"
  let some (qs,k) := driveJournal j xs | throw "ordinary execution"
  let some (some (rs,z)) := Next.mixed accountBook roots plan tokenSites j xs | throw "forecast"
  let schedule := fun who => Next.checkCovered who roots plan creator tokenSites j
  expect (schedule accountBook xs && !schedule (accountBook.erase creator.val) xs)
    "full schedule or creator invalidation"
  let check := fun who => Book.check who roots plan tokenSites j xs
  expect (xs.length == 10 && qs.length == 10 && rs.length == 10 && samples k z &&
    Book.ready accountBook creator && check accountBook && TokenPeers.deployed creator tokenSites j qs &&
    !check (accountBook.erase creator.val)) "book or forecast coverage"
  let [p0,p1] := pools | throw "two pools"
  let mk := fun target => ServiceReplay.Request.funded creator target 0 (EVM.write 4 0x18160ddd) 100000 1 0
  let some batch := (pools ++ tokenSites).mapM mk | throw "local envelopes"
  let some approve := ServiceReplay.Request.funded creator p0 0
    (EVM.write 4 0x095ea7b3 ++ EVM.write 32 p1.val ++ EVM.write 32 23) 100000 1 0 | throw "local approve"
  let some allowance := ServiceReplay.Request.funded creator p0 0
    (EVM.write 4 0xdd62ed3e ++ EVM.write 32 creator.val ++ EVM.write 32 p1.val) 100000 1 0 | throw "local allowance"
  let paid := approve :: batch ++ [allowance]
  let free := paid.map fun i => {i with fee := none}
  let admit := Book.budgeted accountBook roots plan tokenSites j
  let accepts := Book.preflight accountBook roots plan tokenSites
  expect (paid.length == 6 && !accepts paid && accepts free && admit paid && admit free &&
    !admit [approve,{allowance with fee := some (j.ledger.balance creator)}] &&
    !Book.budgeted (accountBook.erase p1.val) roots plan tokenSites j paid &&
    !admit [{approve with frame := {approve.frame with codeAt := p1}}] &&
    !admit xs) "local admission"
  for batch in [free,paid,paid ++ free] do
    let some (qs,_) := driveJournal j batch | throw "local execution"
    expect (qs.all (fun q => q.receipt.observed.isEmpty && q.receipt.exit.success) &&
      Book.covers accountBook roots tokenSites qs && batch.all (ServiceRoots.inPlan plan) &&
      qs.getLast?.map (·.receipt.exit) == some (.returned (EVM.write 32 23))) "local results"
  let mut before := j
  let [a,b] := tokenSites | throw "token count"
  let [x,y] := pools | throw "pool count"
  let cfg : Registry.Config := ⟨a,b,x,y⟩
  let stale := {cfg with poolA := y, poolB := x}
  let mut deposits := 0
  let mut orders := 0
  let mut reads := 0
  for t in activity, q in qs, r in rs, i in xs, n in [:xs.length] do
    let (after,some (.frame _ f o _ _)) ← ValueReplay.checkTx images accounts before t | throw "missing frame"
    expect (onChain after (n+2)) s!"storage mismatch {n}"
    let owner := i.frame.owner
    if let some (.liquidity true) := Next.liquidityRow i.frame then
      deposits := deposits + 1
      let change := fun c => Next.checkChange c accountBook tokenSites owner before i
      expect (change cfg && !change stale) s!"first deposit {n}"
    if let some (.routed kind) := Next.routeRow i.frame then
      orders := orders + 1
      let check := fun c s => Next.checkRouteOrder c accountBook tokenSites owner s i
      let p := Market.Route.Trade.path cfg (i.credit before) i.frame kind
      let dirty := {before with ledger.state.current := fun addr key =>
        if addr == factorySite && key == p.target.val then p.peer.val + 2^160
        else before.ledger.state.current addr key}
      expect (check cfg before && !check stale before && !check cfg dirty) s!"trade route {n}"
    for b in o.observed do
      if b.frame.codeAt == factorySite then
        reads := reads+1
        expect (b.kind == .staticCall && (tokenSites.zip pools).any fun (token,pool) =>
          b.frame.data == EVM.write 4 0x06f2bf62 ++ EVM.write 32 token.val &&
          b.exit == .returned (EVM.write 32 pool.val)) s!"invalid factory read {n}"
    for c in [q,r] do
      let u := c.receipt
      let settled := i.settle before u
      expect (c.frame == f && u.exit == o.exit && u.gasLeft == o.gasLeft && u.observed == o.observed &&
        settled.ledger.state.logs == t.logs && samples settled after) s!"Anvil mismatch {n}"
    before := after
  expect (deposits == 2 && orders == 3) "first deposits or order coverage"
  expect (reads == 5 && samples before k) "factory read count or closing ledger"
  let some more := ServiceReplay.Request.funded creator factorySite 0
    (EVM.write 4 0x1648f38e ++ EVM.write 32 0xabcd) 1000000 0 0 | throw "CREATE control"
  expect (!schedule accountBook (xs ++ [more]) && !ServiceRoots.inPlan plan more && (driveJournal j [more]).isNone &&
    (Next.mixed accountBook roots plan tokenSites j [more]).isNone) "CREATE entered the trading phase"

#eval show IO Unit from do
  match history with
  | .error msg => throw (IO.userError msg)
  | .ok _ => IO.println "2 CREATE + setup, 10 Anvil receipts, 5 live registry reads, 2 deposits, 3 orders, covered schedule, journal and forecast agree"
end Hence.Request
"""


PROOF = r"""
namespace Hence.Request
open IR.Auto IR.Auto.Batch IR.Auto.ServiceReplay Market.FactoryHistory

def profile : FactorySeries.Profile := ⟨net.cfg,codeFactory,boot,body,factoryEntry,factorySite⟩

def publication : Option Market.FactoryHistory.Start := do
  guard (registrations.length = pools.length ∧ pools.length = tokenSites.length)
  let issues ← (registrations.zip (tokenSites.zip pools)).mapM fun (r,a,p) => do
    let i ← AtomicFactory.request factorySite r
    return (⟨a,p,i⟩ : FactorySeries.Issue)
  return ⟨initial,launches,creator,tokenSites,issues⟩

theorem deployedBeforeTrades :
    ∃ i, publication = some i ∧ Started initFactory profile i := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,linked,_⟩ := delivered
  have accepted : publication.any (acceptsStart initFactory profile) = true := by native_decide
  obtain ⟨i,eq,ok⟩ := (Option.any_eq_true _ _).mp accepted
  exact ⟨i,eq,linked factorySite i ok⟩

def scenario : Option Market.FactoryHistory.Input := do
  let i ← publication
  let xs ← FundedInputs.requests activity
  let who := Market.Replay.Book.fromAddresses i.creator (i.issues.map (·.pool) ++ i.tokens) xs
  return ⟨i,who,some xs⟩

theorem deployedAndTraded :
    ∃ i, scenario = some i ∧ InputAudit initFactory profile i := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,linked,_⟩ := delivered
  have accepted : scenario.any (admitsInputs initFactory profile) = true := by native_decide
  obtain ⟨i,eq,ok⟩ := (Option.any_eq_true _ _).mp accepted
  exact ⟨i,eq,inputAudit (boot := initFactory) (net := profile) (i := i) linked ok⟩

def controls : Bool := Id.run do
  let some i := scenario | return false
  let a :: b :: _ := i.issues | return false
  let publish := acceptsStart initFactory profile
  let test := accepts initFactory profile
  let extra := {i with participants := factorySite.val :: i.participants}
  let audit := admitsInputs initFactory profile
  let some (x :: xs) := i.requests | return false
  let wrong := {x with frame := {x.frame with codeAt := factorySite, owner := factorySite}}
  return publish {i.toStart with issues := [a]} &&
    !publish {i.toStart with issues := [{a with pool := b.pool}]} &&
    !publish {i.toStart with issues := [a,a]} &&
    !publish {i.toStart with opening := []} &&
    test extra && !audit extra &&
    !audit {i with requests := some (wrong :: xs)} &&
    !test {i with issues := [{a with pool := b.pool},b]} &&
    !test {i with issues := [a,{b with asset := a.asset}]} &&
    !test {i with participants := i.participants.erase i.creator.val} &&
    !test {i with requests := none}

example : controls = true := by native_decide
#print axioms deployedBeforeTrades
#print axioms deployedAndTraded
end Hence.Request
"""


def certificate(data):
    files = factory.market.read(ROOT / "examples/historical", factory.SOURCES)
    for name in factory.market.IMAGES:
        files[name] = (raw(hexfile(ROOT / "backend" / ("market." + name))) + "\n").encode()
    names, ids = factory.schema(files)
    boot, code = build(next(factory.market.images(files)), compact=True, **names)
    expected, generated = factory.request(files, boot, code, plan=(names, ids))
    imports, namespace, rest = data.partition("namespace Hence.Request")
    return (imports + expected + generated.removeprefix("import Expected\n") +
            namespace + rest + CHECKS + PROOF)


def main():
    toolchain.verify(toolchain.BIN / "anvil", toolchain.TOOLS["anvil"][1])
    os.environ["PATH"] = str(toolchain.BIN) + os.pathsep + os.environ["PATH"]
    with chain.anvil() as node:
        data = inputs(node)
    lake_build.build(*MODULES, *factory.MODULES)
    with TemporaryDirectory() as folder:
        path = Path(folder) / "FactoryHistory.lean"
        path.write_text(certificate(data))
        lake_build.run(ROOT, "env", "lean", "--trust=0", path, check=True)


if __name__ == "__main__":
    main()

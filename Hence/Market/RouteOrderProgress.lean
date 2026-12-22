import Hence.Market.OrderForecast
import Hence.Market.NextRoute
import Hence.Registry.Code

/-! Economic results for the eight routed methods. Predict both prices,
    the intermediate ETH payment and all observable child replies from
    the order and current reserves. Check them against the existing exact
    parent model, which meters and runs the actual children. -/
namespace Hence.Market.Route.Trade
open World World.Execution IR.Auto Replay.Next.OrderForecast
open Direct
open Direct.Meter (token)
open DSL.Exchange (price)

structure Fill extends Direct.Order.Fill where
  ether : Nat
  deriving Repr

structure Path where
  source : Address
  peer : Address
  target : Address
  recipient : Address
  deriving Repr

def path (registry : Registry.Config) (j : State) (f : Frame) (kind : Kind) : Path :=
  let d := kind.order (Pure.input f)
  let peer := if d.market = .token then registry.lookup d.address else Costed.address d.address
  ⟨token j f.owner,peer,token j peer,Costed.address (d.recipient.getD f.sender.val)⟩

private def factory (j : State) (f : Frame) :=
  Costed.address ((project j f.owner).current Exchange.factorySlot)

/-- A direct exchange order does not depend on the registry. For a lookup,
    bind the supplied configuration to the actual immutable registry code.
    Zero and self are refused before any trade with a peer. -/
def linked (tokens : List Address) (registry : Registry.Config) (j : State) (f : Frame)
    (kind : Kind) (p : Path) :=
  let d := kind.order (Pure.input f)
  let asset := fun x => tokens.contains x && !Calls.precompile x && j.ledger.code x == Hence.Token.code
  asset p.source && (project j f.owner).current 0 == p.source.val &&
    j.ledger.state.transient f.owner 0 == 0 &&
    (d.market == .exchange || (decide registry.Valid && !Calls.precompile (factory j f) &&
      j.ledger.code (factory j f) == registry.runtime)) &&
    (p.peer == 0 || p.peer == f.owner ||
      (!Calls.precompile p.peer && j.ledger.code p.peer == code &&
        j.ledger.state.transient p.peer 0 == 0 && asset p.target && p.source != p.target &&
        (project j p.peer).current 0 == p.target.val &&
        (d.market == .exchange || d.address == p.target.val)))

private def word (n : Nat) : Exit := .returned (EVM.write 32 n)

private def balance (j : State) (owner x : Address) :=
  Child.read owner x (Balance.query owner) (word (TokenPeers.reserve j owner x))

private def insufficient (name : String) (owner : Address) (haveAmount need : Nat) : Exit :=
  .reverted (EVM.write 4 (EVM.methodID (name ++ "(address,uint256,uint256)")) ++
    EVM.write 32 owner.val ++ EVM.write 32 haveAmount ++ EVM.write 32 need)

/-- Collection happens before the peer purchase, including when a minimum
    output check will fail inside the peer. -/
private def forward (j : State) (f : Frame) (p : Path) (calls : List Child)
    (mode : Peer.Mode) (sold eth : Nat) (bought : Option Nat) : Prediction Fill := Id.run do
  let allowance := Sell.allowance j f p.source
  let funds := TokenPeers.reserve j f.sender p.source
  let answer := if sold > allowance then insufficient "ERC20InsufficientAllowance" f.owner allowance sold
    else if sold > funds then insufficient "ERC20InsufficientBalance" f.sender funds sold
    else word 1
  let pull := Transfer.Request.transferFrom f.sender f.owner sold
  let calls := calls ++ [.call f.owner p.source 0 pull.bytes answer]
  if !answer.success then return {calls}
  let pay := Child.call f.owner p.peer eth (mode.data (Pure.input f) p.recipient)
  if p.recipient == p.peer || p.recipient == 0 then
    return {calls := calls ++ [pay (.reverted [])]}
  let read := balance j p.peer p.target
  let some n := bought | return {calls := calls ++ [pay (.reverted []),read]}
  let (reply,result) := match mode with
    | .input => (n,n)
    | .output _ => (eth,sold)
  let send := Transfer.Request.transfer p.recipient n
  return {calls := calls ++ [pay (word reply),read,.call p.peer p.target 0 send.bytes (word 1)]
          fill := some ⟨⟨sold,n,result⟩,eth⟩}

/-- An input price works forward. An output price first asks how much ETH
    buys the desired tokens, then how many source tokens buy that ETH.
    No gas budget, receipt or child answer enters either calculation. -/
def predict (j : State) (f : Frame) (kind : Kind) (p : Path) : Prediction Fill := Id.run do
  let snap := snapshot (Execution.start j f)
  if ¬ kind.Ready snap then return {calls := []}
  let d := kind.order snap.input
  let calls := if d.market = .token then
      [Child.read f.owner (factory j f) (Exchange.Factory.query (Costed.address d.address))
        (word p.peer.val)]
    else []
  if ¬ d.admissible (ambient snap) p.peer.val then return {calls}
  let sell := price d.exact (TokenPeers.reserve j f.owner p.source) (j.ledger.balance f.owner)
  let buy := price d.exact (j.ledger.balance p.peer) (TokenPeers.reserve j p.peer p.target)
  let read := balance j f.owner p.source
  match d.exact with
  | .input =>
    let calls := calls ++ [read]
    let .success eth := sell d.amount | return {calls}
    if eth < d.etherLimit then return {calls}
    let bought := match buy eth with
      | .success n => if d.limit ≤ n then some n else none
      | .failure _ => none
    return forward j f p calls .input d.amount eth bought
  | .output =>
    let quote := Child.read f.owner p.peer (Peer.quoteData snap.input)
    let reply := buy d.amount
    let calls := calls ++ [quote (Exchange.Answer.discharge (some reply)),balance j p.peer p.target]
    let .success eth := reply | return {calls}
    let calls := calls ++ [read]
    let .success sold := sell eth | return {calls}
    if sold > d.limit || eth > d.etherLimit then return {calls}
    return forward j f p calls (.output sold) sold eth (some d.amount)

def events (f : Frame) (p : Path) (a : Fill) := [
  Liquidity.unitLog p.source.val f.sender.val f.owner.val a.sold,
  Liquidity.unitLog p.target.val p.peer.val p.recipient.val a.bought,
  Direct.tokenPurchase p.peer.val f.owner.val a.ether a.bought,
  ethPurchase f.owner.val f.sender.val a.sold a.ether]

open IR.Auto.ServiceReplay in
def Delivered (k : State) (i : Request) (p : Path) (a : Fill) (o : Outcome) : Prop :=
  let j := i.credit k
  let b := i.settle k o
  i.frame.value = 0 ∧ o.exit = .returned (EVM.write 32 a.result) ∧
    Sell.pulled k b i.frame p.source a.sold ∧
    Direct.Order.moved k b p.peer p.target p.recipient a.bought ∧
    Sell.paid j b i.frame p.peer a.ether ((i.limit - i.used o o.pending) * i.fee.getD 0) ∧
    b.ledger.state.logs = j.ledger.state.logs ++ events i.frame p a

instance (k : State) (i : IR.Auto.ServiceReplay.Request) (p : Path) (a : Fill) (o : Outcome) :
    Decidable (Delivered k i p a o) := by unfold Delivered; dsimp only; infer_instance

end Hence.Market.Route.Trade

namespace Hence.Market.Replay.Next
open World World.Execution IR.Auto.ServiceReplay Route.Trade
attribute [local irreducible] run project
set_option maxRecDepth 30000

def routePrediction (registry : Registry.Config) (k : State) (i : Request) (kind : Route.Kind) :=
  let j := i.credit k
  predict j i.frame kind (path registry j i.frame kind)

def routeFill (registry : Registry.Config) (k : State) (i : Request) (kind : Route.Kind) :=
  (routePrediction registry k i kind).fill

def checkRouteOrder (registry : Registry.Config) (who : List Nat) (tokens : List Address)
    (owner : Address) (k : State) (i : Request) :=
  (routeRow i.frame).any fun
    | .routed kind =>
      let j := i.credit k
      let p := path registry j i.frame kind
      linked tokens registry j i.frame kind p &&
        OrderForecast.check i (predict j i.frame kind p) (Delivered k i p) (route who owner k i)
    | _ => false

def RoutedOrder (registry : Registry.Config) (k : State) (i : Request) (kind : Route.Kind)
    (o : Outcome) :=
  OrderForecast.Matches k i (routePrediction registry k i kind)
    (Delivered k i (path registry (i.credit k) i.frame kind)) o

def RouteOrders (who : List Nat) (tokens : List Address)
    (owner : Address) (k : State) : Prop :=
  ∀ registry i, checkRouteOrder registry who tokens owner k i = true →
    ∃ kind o, routeRow i.frame = some (.routed kind) ∧
      route who owner k i = some (some o) ∧
      driveJournal k [i] = some ([i.record k o],i.settle k o) ∧ RoutedOrder registry k i kind o

theorem routeOrders {who : List Nat} {tokens : List Address}
    {owner : Address} {k : State} (h : Routes who owner k) :
    RouteOrders who tokens owner k := by
  intro registry i pass
  simp only [checkRouteOrder,Option.any_eq_true] at pass
  obtain ⟨op,found,ok⟩ := pass
  cases op with
  | routed kind =>
    obtain ⟨_,pass⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨o,answer,ran,post⟩ := OrderForecast.checked
      (k := k) (i := i) (r := route who owner k i) (fun o ok => h i (some o) ok) pass
    exact ⟨kind,o,found,answer,ran,post⟩
  | _ => contradiction

end Hence.Market.Replay.Next

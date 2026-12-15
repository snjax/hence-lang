import FormalEVM.IR.Auto.ServiceLimits
import FormalEVM.IR.Auto.ServiceDecoder
import FormalEVM.DSL.Exchange.Route.Model
import FormalEVM.World.GateWrites

/-! Bind a routed exchange to the program before and after a possible
    factory query. The guard on the returned address is evaluated with
    arbitrary memory, including bytes left by the external call. -/
namespace FormalEVM.IR.Auto.ServiceRoutes
open DSL DSL.Service DSL.Exchange DSL.Exchange.Full EVM World.Execution ServiceReplay

inductive Test
  | input (g : Guard)
  | nonzero
  | notSelf

def Test.demand (peer : Expr) : Test → Service.Action
  | .input g => g.demand
  | .nonzero => Liquidity.Term.demand (peer.ne (.addr 0))
  | .notSelf => Liquidity.Term.demand (peer.ne Liquidity.Term.who)

def passesAt (d : Snapshot) (peer : Nat) : List Test → Prop
  | [] => True
  | .input g :: gs => g.holds d ∧ passesAt d peer gs
  | .nonzero :: gs => peer ≠ 0 ∧ passesAt d peer gs
  | .notSelf :: gs => peer ≠ d.owner ∧ passesAt d peer gs

open ServiceLimits (Bound)

structure Hop where
  reader : Decoder
  lookup : Bool
  exact : Exact
  transfer : Bool
  shared : List Test
  limits : List Bound
  resume : Nat
  pricing : Nat

def Hop.order (h : Hop) : Route.Order :=
  ⟨if h.lookup then .token else .exchange, h.exact, 0, 0, 0, 0, if h.transfer then some 0 else none, 0⟩

def Hop.target (h : Hop) (d : Snapshot) := arg d (if h.transfer then 5 else 4)
def Hop.recipient (h : Hop) (d : Snapshot) := if h.transfer then arg d 4 else d.caller

/-- Recompose the complete suffix, including variable price constraints,
    from the declared market and method roles. -/
def Hop.suffix (h : Hop) (peer : Expr) : List Service.Action :=
  let i := Route.Build.count h.order
  let out := h.exact == .output
  let quote := if out then Expr.response i else .arg 0
  let j := if out then i+1 else i
  let price := Route.Build.price h.exact j quote
  let to := Route.Build.destination h.order
  let before := if out then [Liquidity.Term.request peer Route.peerPrice [.arg 0]] else []
  let (sold,eth,tokens) := if out then (price,quote,Expr.arg 0) else (Expr.arg 0,price,Expr.arg 1)
  before ++ Liquidity.Term.readReserve :: Trade.Build.arithmetic h.exact (.response j) Liquidity.Term.cash quote
    (h.limits.map (fun l => Liquidity.Term.demand (l.test price quote)) ++ Route.Build.forward h.exact (j+1) peer to sold eth tokens)

/-- Only total expression checks may be removed. A response can be read
    only after its request. No other call can precede the pricing suffix. -/
def Hop.matchesEntry (h : Hop) (e : Entry) : Bool := Id.run do
  let .finish actions result := e.body | return false
  let o := h.order
  let asset := Route.Build.last o
  let peer := if h.lookup then Expr.response 0 else asset
  let request := Liquidity.Term.request (.scalar "factory") Liquidity.registry [asset]
  let front := actions.takeWhile (fun a => match a with
    | .rule ⟨_, .call _⟩ _ => a == request
    | _ => true)
  let guards := front.filter fun a => !(totalCheck e.inputs.length a)
  let early := h.reader.guards.map Guard.demand
  let split := early.length + (if h.lookup then 1 else 0)
  let shared := (guards.drop split).filter fun a =>
    !(h.lookup && a == Liquidity.Term.check (.response 0))
  return decide (e.name = h.reader.name ∧ e.inputs = Route.Build.types o ∧
    e.inputs = h.reader.types ∧ e.outputs = [.uint] ∧ e.payable = false ∧
    result = [Route.Build.value h.exact (Route.Build.count o)] ∧
    guards.take split = early ++ (if h.lookup then [request] else []) ∧
    shared = h.shared.map (Test.demand peer) ∧
    actions.drop front.length = h.suffix peer) &&
    h.limits.all (fun l => decide (l.idx < 4) && (!l.second || h.exact == .output))

def linked (raw : List Nat) (deps : Imports) (hs : List Header) (hops : List Hop) : Bool :=
  match parse raw deps with
  | .error _ => false
  | .ok p => decide (hops.length = 8 ∧ (hops.map (·.reader.name)).Nodup) &&
    [true,false].all (fun lookup => [Exact.input,.output].all fun x => [true,false].all fun t =>
      hops.any (fun h => h.lookup == lookup && h.exact == x && h.transfer == t)) &&
    hops.all (fun h => p.methods.any h.matchesEntry && hs.any (fun g =>
      g.name == h.reader.name && g.body == h.reader.start && g.before.isNone))

def Hop.checked (h : Hop) (code : Bytes) (bad : Nat) : Prop :=
  ∀ d : Snapshot, CheckedPath code d ⟨h.reader.start,[],[]⟩
    (fits h.reader.types d.input ∧ h.reader.extra d) h.reader.finish bad [h.target d,h.recipient d]

def Hop.jump (h : Hop) (code : Bytes) (find : Nat) : Prop :=
  ∀ d : Snapshot, ReadPath code d ⟨h.reader.finish+4,[h.target d,h.recipient d],[]⟩
    (if h.lookup then 17 else 11)
    (if h.lookup then ⟨find,[h.target d,h.resume,h.recipient d],[]⟩
     else ⟨h.resume,[h.target d,h.recipient d],[]⟩)

def sharedPath (code : Bytes) (resume pricing bad : Nat) (tests : List Test) : Prop :=
  ∀ (d : Snapshot) (peer recipient : Nat) (m : Bytes),
    CheckedPath code d ⟨resume,[peer,recipient],m⟩ (passesAt d peer tests)
      pricing bad [peer,recipient] m

structure EntryPath (h : Hop) (code : Bytes) (bad find : Nat) : Prop where
  check : h.checked code bad
  acquire : Gate.Acquire code h.reader.finish
  jump : h.jump code find
  positive : ∀ d peer, h.exact = .input → h.reader.extra d → passesAt d peer h.shared →
    0 < arg d 0
  resume : h.resume ∈ jumpdests code
  guard : sharedPath code h.resume h.pricing bad h.shared

abbrev Sites := Exact → Nat × Nat

/-- Each return address has its own checked jump destination and guard
    path in EntryPath. Only the price calculation is shared by direction. -/
def aligned (hops : List Hop) (sites : Sites) :=
  hops.all fun h => h.pricing == (sites h.exact).2

structure Settlement where
  price : Nat
  collected : Nat
  reserve : Nat

abbrev Settlements := Exact → Settlement

def Hop.priced (h : Hop) (code : Bytes) (bad collect : Nat) (s : Settlement) :=
  ∀ (d : Snapshot) (price quote peer to : Nat) (m : Bytes),
    let tail := if h.exact == .input then [price,peer,to] else [price,quote,peer,to]
    let amount := if h.exact == .input then arg d 0 else price
    CheckedPath code d ⟨s.price,tail,m⟩ (h.limits.all (·.holds d.input price quote) = true)
      collect bad (amount :: s.collected :: tail) m

/-- The exact-input route goes straight to the reserve request. Output
    instead calls the peer before requesting the local token balance. -/
def reservePath (code : Bytes) (pc query reserve : Nat) :=
  ∀ (d : Snapshot) (peer to : Nat) (m : Bytes),
    ReadPath code d ⟨pc,[peer,to],m⟩ 17 ⟨query,[peer,reserve,to],m⟩

structure Certificate (raw : List Nat) (deps : Imports) (code : Bytes)
    (q : Bucket.Plan) (ts : Targets) (receiver : Nat) (hs : List Header) (rs : List Decoder)
    (hops : List Hop) (find : Nat) (sites : Sites)
    (query collect : Nat) (settlements : Settlements) : Prop where
  decoded : Decoding raw deps code q ts receiver hs rs
  parsed : linked raw deps hs hops = true
  connected : aligned hops sites = true
  readers : ∀ h ∈ hops, h.reader ∈ rs
  paths : ∀ h ∈ hops, EntryPath h code (GatedBucket.rejectPC q) find
  reserve : reservePath code (sites .input).2 query (settlements .input).reserve
  returns : ∀ k, (settlements k).reserve ∈ jumpdests code ∧
    (settlements k).price ∈ jumpdests code ∧ (settlements k).collected ∈ jumpdests code
  priced : ∀ h ∈ hops, h.priced code (GatedBucket.rejectPC q) collect (settlements h.exact)

end FormalEVM.IR.Auto.ServiceRoutes

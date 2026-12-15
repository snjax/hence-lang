import FormalEVM.IR.Auto.ServiceLimits
import FormalEVM.IR.Auto.ServicePrefixEquiv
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

def Hop.endpoint (r : Hop) : Endpoint :=
  let e := {DSL.Exchange.Full.Route.Build.entry r.order with name := r.reader.name}
  ⟨e.name,e.canonical,e.inputs⟩

def Hop.target (h : Hop) (d : Snapshot) := arg d (if h.transfer then 5 else 4)
def Hop.recipient (h : Hop) (d : Snapshot) := if h.transfer then arg d 4 else d.caller

/-- Source steps after the optional peer quote, shared by the compiler
    shape check and the replay of the method on actual external replies. -/
def pricedSteps (e : Exact) (j : Nat) (target to quote : DSL.Expr) (bounds : List Bound) : List Service.Action :=
  let px := Route.Build.price e j quote
  let (sold,eth,tokens) := if e == .output then (px,quote,DSL.Expr.arg 0)
    else (DSL.Expr.arg 0,px,DSL.Expr.arg 1)
  Liquidity.Term.readReserve :: Trade.Build.arithmetic e (.response j) Liquidity.Term.cash quote
    (bounds.map (fun (g : Bound) => Liquidity.Term.demand (g.test px quote)) ++
      Route.Build.forward e (j+1) target to sold eth tokens)

def resolvedSteps (e : Exact) (j : Nat) (target to : DSL.Expr) (bounds : List Bound) :=
  match e with
  | .input => pricedSteps e j target to (.arg 0) bounds
  | .output => Liquidity.Term.request target Route.peerPrice [.arg 0] ::
      pricedSteps e (j+1) target to (.response j) bounds

/-- Price tests come from this method, even if another method shares the
    pricing subroutine or the same compiled limit block. -/
def Hop.suffix (h : Hop) (peer : Expr) : List Service.Action :=
  resolvedSteps h.exact (Route.Build.count h.order) peer (Route.Build.destination h.order) h.limits

/-- A peer passed in calldata needs no lookup. Its early and shared tests
    belong to one read-only phase. Preserve total checks as well, so the
    comparison holds even before ABI argument availability is known.
    A registry lookup fixes the boundary between the two phases. -/
def Hop.schedule (h : Hop) (n : Nat) (front : List Service.Action) : List Service.Action :=
  if h.lookup then front else
    h.reader.guards.map Guard.demand ++
      h.shared.map (Test.demand (Route.Build.last h.order)) ++ front.filter (totalCheck n)

/-- Only total expression checks may be removed. A response can be read
    only after its request. No other call can precede the pricing suffix. -/
def Hop.matchesEntry (h : Hop) (e : Entry) : Bool := Id.run do
  let .finish actions result := e.body | return false
  let o := h.order
  let asset := Route.Build.last o
  let peer := if h.lookup then Expr.response 0 else asset
  let request := Liquidity.Term.request (.scalar "factory") Liquidity.registry [asset]
  let front := h.schedule e.inputs.length (actions.takeWhile (fun a => match a with
    | .rule ⟨_, .call _⟩ _ => a == request
    | _ => true))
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
    PrefixEquiv.agrees e.body (.finish (front ++ h.suffix peer) result) = true) &&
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

/-- A straight-line limit block can serve multiple methods with identical tests. -/
def Hop.limitPath (h : Hop) (code : Bytes) (bad collect : Nat) (s : Settlement)
    (pc : Nat) (d : Snapshot) :=
  ∀ (price quote peer to : Nat) (m : Bytes),
    let tail := if h.exact == .input then [price,peer,to] else [price,quote,peer,to]
    let amount := if h.exact == .input then arg d 0 else price
    CheckedPath code d ⟨pc,tail,m⟩ (h.limits.all (·.holds d.input price quote) = true)
      collect bad (amount :: s.collected :: tail) m

/-- Pricing may merge methods. The selector is still the one admitted by
    dispatch, even after lookup, external queries and the price kernel. -/
def Hop.priced (h : Hop) (code : Bytes) (bad collect : Nat) (s : Settlement) :=
  ∀ d : Snapshot, Region.sig d.input = ServiceRoute.tag h.endpoint →
    h.limitPath code bad collect s s.price d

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

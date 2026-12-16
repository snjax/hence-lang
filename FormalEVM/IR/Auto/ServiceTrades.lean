import FormalEVM.IR.Auto.ServiceAdmissionPath
import FormalEVM.IR.Auto.ServiceConjunction
import FormalEVM.IR.Auto.ServiceGuardPrefix
import FormalEVM.DSL.Exchange.Trade.Model
import FormalEVM.IR.Auto.ServicePriceInputs

/-! A proof obligation for variable pure guards before the first interaction.
    The source determines the order, recipient, and complete settlement suffix.
    Only the front through arrival at the lock is certified here. -/
namespace FormalEVM.IR.Auto.ServiceTrades
open DSL DSL.Service DSL.Exchange DSL.Exchange.Full EVM World.Execution ServiceReplay

structure Route where
  name : String
  ether : Bool
  exact : Exact
  transfer : Bool
  guards : List Guard
  start : Nat
  acquire : Nat
  strict : Bool := false

def Route.order (r : Route) : Trade.Order :=
  let to := if r.transfer then some 0 else none
  if r.ether then .ether r.exact 0 0 to else .token r.exact 0 0 0 to

def Route.index (r : Route) := if r.ether then 2 else 3

def Route.valid (r : Route) (d : Snapshot) :=
  (r.transfer = true → arg d r.index < 2^160) ∧ passes d r.guards

def Route.stack (r : Route) (d : Snapshot) : List Nat :=
  let recipient := if r.transfer then arg d r.index else d.caller
  if r.ether && r.exact == .input then [arg d 0,recipient] else [recipient]

/-- Check all demands verbatim, skipping only total reads of sender and
    in-range arguments. All remaining actions and outputs must match. -/
def Route.matchesEntry (r : Route) (e : Entry) : Bool := Id.run do
  let spec := Trade.Build.entry r.order r.strict
  let .finish actions out := e.body | return false
  let .finish expected result := spec.body | return false
  let front := actions.takeWhile (· != Liquidity.Term.readReserve)
  let suffix := expected.dropWhile (· != Liquidity.Term.readReserve)
  let checks := front.filter fun a => !(totalCheck e.inputs.length a)
  return decide (r.name = e.name ∧ e.inputs = spec.inputs ∧ e.outputs = spec.outputs ∧
    e.payable = spec.payable ∧ out = result ∧ suffix ≠ [] ∧ Conjunction.sameBlock (actions.drop front.length) suffix = true ∧
    checks = r.guards.map Guard.demand ∧ r.guards.all (ServiceGuardPrefix.within e.inputs.length) = true)

def receiveStrict (p : Program) :=
  Conjunction.agrees p.receive (Trade.Build.entry .receive true).body

def linked (raw : List Nat) (deps : Imports) (hs : List Header) (routes : List Route) : Bool :=
  match parse raw deps with
  | .error _ => false
  | .ok p => decide (Conjunction.agrees p.receive (Trade.Build.entry .receive (receiveStrict p)).body = true ∧
      routes.length = 8 ∧ (routes.map Route.name).Nodup) &&
    [true,false].all (fun ether => [Exact.input,.output].all fun x => [true,false].all fun t =>
      routes.any (fun r => r.ether == ether && r.exact == x && r.transfer == t)) &&
    routes.all (fun r => p.methods.any r.matchesEntry && hs.any (fun h =>
      h.name == r.name && h.body == r.start && h.before.isNone))

def Route.site (r : Route) (locks : ServiceReserve.Sites) :=
  locks (if r.ether then .ethToToken else .tokenToEth) r.exact

def Checked (r : Route) (code : Bytes) (reject : Nat) : Prop :=
  ∀ d : Snapshot, CheckedPath code d ⟨r.start,[],[]⟩ (r.valid d) r.acquire reject (r.stack d)

def Receiving (code : Bytes) (receiver acquire reject : Nat) : Prop :=
  ∀ (d : Snapshot) (tag : Nat),
    CheckedPath code d ⟨receiver,[tag],[]⟩ (0 < d.input.value) acquire reject [1,d.caller]

structure Certificate (raw : List Nat) (deps : Imports) (code : Bytes)
    (q : Bucket.Plan) (ts : Targets) (receiver : Nat) (hs : List Header) (routes : List Route)
    (query : Nat) (locks : ServiceReserve.Sites) : Prop where
  admitted : Admission raw deps code q ts receiver hs
  parsed : linked raw deps hs routes = true
  reserves : ServiceReserve.Certificate code query (GatedBucket.rejectPC q) locks
  connected : routes.all (fun r => r.acquire == (r.site locks).acquire) = true
  positive : ∀ r ∈ routes, ∀ d : Snapshot, r.valid d →
    0 < ServicePriceInputs.amount d (if r.ether then .ethToToken else .tokenToEth) r.exact
  paths : ∀ r ∈ routes, Checked r code (GatedBucket.rejectPC q)
  receive : Receiving code receiver (locks .ethToToken .input).acquire (GatedBucket.rejectPC q)

/-- The empty call is checked against the actual translated program, even
    when the order or multiplicity of its initial conditions has changed. -/
theorem Certificate.receive_model {raw deps code q ts receiver hs routes query locks p}
    (h : Certificate raw deps code q ts receiver hs routes query locks)
    (src : Translation raw deps p) (a : DSL.Ambient) (c : DSL.Context) (rs : List Answer) :
    p.execute .empty a c rs =
      ({p with receive := some (Trade.Build.entry .receive (receiveStrict p)).body}).execute .empty a c rs := by
  have facts := h.parsed
  unfold linked at facts
  rw [ServiceReplay.translated src] at facts
  have ok := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp facts).1).1
  exact Conjunction.execute (of_decide_eq_true ok).1 a c rs

end FormalEVM.IR.Auto.ServiceTrades

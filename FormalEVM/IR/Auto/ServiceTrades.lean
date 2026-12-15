import FormalEVM.IR.Auto.ServiceDecoder
import FormalEVM.DSL.Exchange.Trade.Model
import FormalEVM.IR.Auto.ServiceReserve

/-! A proof obligation for variable pure guards before the first interaction.
    The source determines the order, recipient, and complete settlement suffix.
    Only the front through arrival at the lock is certified here. -/
namespace FormalEVM.IR.Auto.ServiceTrades
open DSL DSL.Service DSL.Exchange DSL.Exchange.Full EVM World.Execution ServiceReplay

inductive Guard
  | nonzero (i : Nat)
  | notSelf (i : Nat)
  | after (i : Nat)
  | until (i : Nat)
  | positive (i : Nat)
  | value
  deriving DecidableEq

def arg (d : Snapshot) (i : Nat) := EVM.read 32 (d.input.data.drop (4+32*i))

def Guard.holds (d : Snapshot) : Guard → Prop
  | .nonzero i => arg d i ≠ 0
  | .notSelf i => arg d i ≠ d.owner
  | .after i => d.time < arg d i
  | .until i => d.time ≤ arg d i
  | .positive i => 0 < arg d i
  | .value => 0 < d.input.value

def passes (d : Snapshot) : List Guard → Prop
  | [] => True
  | g::gs => g.holds d ∧ passes d gs

def Guard.clause : Guard → Expr
  | .nonzero i => .ne (.arg i) (.addr 0)
  | .notSelf i => .ne (.arg i) (.scalar "$self")
  | .after i => .lt (.scalar "$timestamp") (.arg i)
  | .until i => .le (.scalar "$timestamp") (.arg i)
  | .positive i => .lt (.lit 0) (.arg i)
  | .value => .lt (.lit 0) (.scalar "$value")

structure Route where
  name : String
  ether : Bool
  exact : Exact
  transfer : Bool
  guards : List Guard
  start : Nat
  acquire : Nat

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
  let spec := Trade.Build.entry r.order
  let .finish actions out := e.body | return false
  let .finish expected result := spec.body | return false
  let front := actions.takeWhile (· != Liquidity.Term.readReserve)
  let suffix := expected.dropWhile (· != Liquidity.Term.readReserve)
  let checks := front.filter fun
    | .rule ⟨[],.check .sender⟩ none => false
    | .rule ⟨[],.check (.arg i)⟩ none => decide (e.inputs.length ≤ i)
    | _ => true
  return decide (r.name = e.name ∧ e.inputs = spec.inputs ∧ e.outputs = spec.outputs ∧
    e.payable = spec.payable ∧ out = result ∧ suffix ≠ [] ∧ actions.drop front.length = suffix ∧
    checks = r.guards.map (fun g => Liquidity.Term.demand g.clause))

def linked (raw : List Nat) (deps : Imports) (hs : List Header) (routes : List Route) : Bool :=
  match parse raw deps with
  | .error _ => false
  | .ok p => decide (p.receive = some (Trade.Build.entry .receive).body ∧ routes.length = 8 ∧ (routes.map Route.name).Nodup) &&
    [true,false].all (fun ether => [Exact.input,.output].all fun x => [true,false].all fun t =>
      routes.any (fun r => r.ether == ether && r.exact == x && r.transfer == t)) &&
    routes.all (fun r => p.methods.any r.matchesEntry && hs.any (fun h =>
      h.name == r.name && h.body == r.start && h.before.isNone))

open scoped Classical in
noncomputable def CheckedPath (code : Bytes) (d : Snapshot) (a : EVM.Frame) (ok : Prop)
    (finish reject : Nat) (stack : List Nat) :=
  if ok then ∃ gas, ReadPath code d a gas ⟨finish,stack,[]⟩
  else Reach code d a reject

namespace CheckedPath
variable {c : Bytes} {d : Snapshot} {a b : EVM.Frame} {ok : Prop}
  {g pc reject y : Nat} {xs ys : List Nat}

theorem step (p : ReadPath c d a g b)
    (q : CheckedPath c d b ok pc reject xs) : CheckedPath c d a ok pc reject xs := by
  unfold CheckedPath at *
  split at q <;> rename_i h
  · obtain ⟨_,rest⟩ := q
    exact (ite_eq_left h).mpr ⟨_,p.trans rest⟩
  · exact (ite_eq_right h).mpr (Reach.step p q)

theorem fork {test : Prop} [Decidable test]
    (short : ys.length ≤ 1022) (must : ok → test)
    (cont : test → CheckedPath c d ⟨y,ys,[]⟩ ok pc reject xs) :
    CheckedPath c d ⟨if test then y else reject,ys,[]⟩ ok pc reject xs := by
  split
  · exact cont ‹_›
  · rename_i h
    unfold CheckedPath
    rw [ite_eq_right (mt must h)]
    exact Reach.done short

theorem done (pass : ok) : CheckedPath c d ⟨pc,xs,[]⟩ ok pc reject xs := by
  unfold CheckedPath
  rw [ite_eq_left pass]
  exact ⟨0,ReadPath.refl _⟩

end CheckedPath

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
  paths : ∀ r ∈ routes, Checked r code (GatedBucket.rejectPC q)
  receive : Receiving code receiver (locks .ethToToken .input).acquire (GatedBucket.rejectPC q)

end FormalEVM.IR.Auto.ServiceTrades

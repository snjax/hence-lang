import FormalEVM.IR.Auto.ServiceTimedAdmission
import FormalEVM.IR.Auto.ServiceRouteEntry
import FormalEVM.IR.Auto.ServiceTradeTiming

/-! Routed methods first decode the peer (or token) and recipient, then
    acquire the lock. The shared tests run later, potentially after a
    registry call. Price both regions and the post-kernel limits separately. -/
namespace FormalEVM.IR.Auto.ServiceRoutes
open DSL.Service EVM World.Execution ServiceReplay
open ServiceTrades (GuardCosts guardCost)

def prefixCost (q : Bucket.Plan) (hs : List Header) (costs : GuardCosts) (r : Hop) : Nat :=
  namedCost q hs r.endpoint (guardCost costs r.reader.start)

def sharedCost (costs : GuardCosts) (r : Hop) := guardCost costs r.resume

def timedShared (code : Bytes) (resume pricing reject : Nat) (tests : List Test) (fee : Nat) :=
  ∀ (d : Snapshot) (peer recipient : Nat) (m : Bytes),
    TimedPath code d ⟨resume,[peer,recipient],m⟩ (passesAt d peer tests)
      pricing reject [peer,recipient] fee m

structure Priced (code : Bytes) (reject : Nat) (hops : List Hop) (costs : GuardCosts) : Prop where
  paths : ∀ r ∈ hops, ∀ d : Snapshot,
    TimedPath code d ⟨r.reader.start,[],[]⟩ (r.valid d) r.reader.finish
      reject (r.stack d) (guardCost costs r.reader.start)
  shared : ∀ r ∈ hops, timedShared code r.resume r.pricing reject r.shared (sharedCost costs r)

theorem timedPrefix {raw : List Nat} {deps : Imports} {code : Bytes} {q : Bucket.Plan}
    {ts : Targets} {receiver find query collect : Nat} {hs : List Header} {rs : List Decoder}
    {hops : List Hop} {sites : Sites} {settlements : Settlements} {r : Hop}
    {p : Program} {d : Snapshot} {costs : GuardCosts}
    (c : Certificate raw deps code q ts receiver hs rs hops find sites query collect settlements)
    (src : Translation raw deps p) (mem : r ∈ hops)
    (hit : Region.sig d.input = ServiceRoute.tag r.endpoint)
    (timed : Priced code (GatedBucket.rejectPC q) hops costs) :
    ∃ h ∈ hs, h.matchesSource p ts r.endpoint = true ∧ h.before = none ∧
      TimedPath code d ⟨5,[],[]⟩ (h.accepts d = true ∧ r.valid d) r.reader.finish
        (GatedBucket.rejectPC q) (r.stack d) (prefixCost q hs costs r) := by
  obtain ⟨entry,recorded⟩ := c.binding src mem
  exact c.decoded.admission.timed src entry recorded d hit (timed.paths r mem d)

/-- Price validation resumes after the kernel. Several methods can share
    its return PC while selecting different limit blocks, so index the
    price by the method's distinct lock site. -/
def priceCost (prices : GuardCosts) (h : Hop) := guardCost prices h.reader.finish

def timedLimit (h : Hop) (code : Bytes) (bad collect : Nat) (s : Settlement)
    (pc : Nat) (d : Snapshot) (gas : Nat) :=
  ∀ (price quote peer to : Nat) (m : Bytes),
    let tail := if h.exact == .input then [price,peer,to] else [price,quote,peer,to]
    let amount := if h.exact == .input then arg d 0 else price
    TimedPath code d ⟨pc,tail,m⟩ (h.limits.all (·.holds d.input price quote) = true)
      collect bad (amount :: s.collected :: tail) gas m

def pricedAt (h : Hop) (code : Bytes) (bad collect : Nat) (s : Settlement) (gas : Nat) :=
  ∀ d : Snapshot, Region.sig d.input = ServiceRoute.tag h.endpoint →
    timedLimit h code bad collect s s.price d gas

theorem pricedAt.forget {h : Hop} {code : Bytes} {bad collect gas : Nat} {s : Settlement}
    (path : pricedAt h code bad collect s gas) : h.priced code bad collect s :=
  fun d hit price quote peer to m => (path d hit price quote peer to m).forget

end FormalEVM.IR.Auto.ServiceRoutes

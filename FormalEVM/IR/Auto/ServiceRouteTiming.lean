import FormalEVM.IR.Auto.ServiceTimedAdmission
import FormalEVM.IR.Auto.ServiceRouteEntry
import FormalEVM.IR.Auto.ServiceTradeTiming

/-! Routed methods first decode the peer (or token) and recipient, then
    acquire the lock. The shared tests run later, potentially after a
    registry call. Price those two regions separately. -/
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

end FormalEVM.IR.Auto.ServiceRoutes

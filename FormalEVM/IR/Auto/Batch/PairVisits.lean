import FormalEVM.IR.Auto.Batch.PairNetwork
import FormalEVM.IR.Auto.ServicePeers
import FormalEVM.World.CodeObservations

/-! Lift an installed callback-free pair provider to the leaf checker. All
    reached calls use actual entry journals and the same finite key scope,
    even if a parent later rolls back or the root is discarded. -/
namespace FormalEVM.IR.Auto.Batch.PairNetwork
open World World.Execution DSL.Fixed Proof ServiceReplay
attribute [local irreducible] World.Execution.run

variable {σ : Type} {guarded : Bool} {boot code : Bytes} {plan : Timed.Plan}
    {ctor : Constructor σ} {slots : σ → List Nat} {pairs : σ → Nat → Nat → Nat}
    {safe : σ → Prop} {p : Bucket.Plan} {events : List Event} {ds : List (Endpoint σ)}
    {gs : List (IR.Auto.Coverage.Group σ)} {r w : List Nat} {live : LP.Scope}

/-- The ambient gate fact must be independently established at the actual
    entry. It is never transported with the persistent state. -/
def leaf (x : Address)
    (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w guarded)
    (policy : guarded = false → IR.Auto.Coverage.localRows gs = true)
    (quiet : World.Execution.Coverage.localOnly code = true) (sep : LP.Separate live) : LeafSpec σ where
  target := x
  accepts := PairHistory.Covers ds r w live
  permit := gate guarded
  ready j a := j.ledger.code x = code ∧ PairHistory.Ready live slots pairs safe a (project j x)
  post j f o a b := PairHistory.ReceiptAt guarded p events slots pairs ds
    (PairHistory.groups gs r w) j a f o b
  transport := by
    rintro j k a ⟨installed,prev⟩ same slotsEq
    exact ⟨same.trans installed,prev.same slotsEq⟩
  certify := by
    rintro j f o a ⟨installed,prev⟩ own atCode scope access exec
    have image := (congrArg j.ledger.code atCode).trans installed
    have pre : PairHistory.Ready live slots pairs safe a (project j f.owner) := by rw [own]; exact prev
    obtain ⟨_,drive⟩ := exec.ran
    have actual := Coverage.Probe.completed exec.supported drive
    obtain ⟨classify,effect⟩ := PairHistory.dispatch cert policy access image exec.supported
      (atCode.trans own.symm) pre scope
    obtain ⟨b,change,post⟩ := PairHistory.close cert sep pre (effect _ actual)
    have same := (watchRun (protect := Executed) (fun _ h => h) rfl actual).2.2
    exact ⟨Coverage.local_quiet quiet image actual,b,⟨actual,classify,change⟩,
      (congrFun same x).trans installed,by rw [← own]; exact post⟩

/-- Recover the DSL receipts in the observed order, preserving duplicate
    calls. The root outcome need not be successful or kept. -/
theorem visits {x : Address}
    {cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w guarded}
    {policy : guarded = false → IR.Auto.Coverage.localRows gs = true}
    {quiet : World.Execution.Coverage.localOnly code = true} {sep : LP.Separate live}
    {s : σ} {qs : List RecordedCall} {k : State} {q : RecordedCall}
    (history : ServiceReplay.Linked (leaf x cert policy quiet sep) s qs k)
    (mem : q ∈ qs) :
    ∃ vs : List Visit, q.receipt.observed = vs.map Visit.observation ∧
      ∀ v ∈ vs, v.ticket.child.owner = x →
        v.ticket.child.codeAt = x ∧ v.ticket.entry.ledger.code x = code ∧
        ∃ a b, PairHistory.Ready live slots pairs safe a (project v.ticket.entry x) ∧
          PairHistory.ReceiptAt guarded p events slots pairs ds (PairHistory.groups gs r w)
            v.ticket.entry a v.ticket.child v.result b ∧
          PairHistory.Ready live slots pairs safe b (project v.result.pending x) := by
  obtain ⟨vs,ordered,checked⟩ := (history.1 q mem).observations
  refine ⟨vs,ordered,?_⟩
  intro v h own
  obtain ⟨atCode,a,b,pre,receipt,post⟩ := (checked v h).verified own
  exact ⟨atCode,pre.1,a,b,pre.2,receipt,post.2⟩

end FormalEVM.IR.Auto.Batch.PairNetwork

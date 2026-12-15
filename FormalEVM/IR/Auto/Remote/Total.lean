import FormalEVM.IR.Auto.Remote.Support
import FormalEVM.IR.Auto.Remote.Sequence.Link
import FormalEVM.World.ExecutionHistory

/-!
Close the unsupported-child case for either call interpreter. The policy
is indexed by code, not by storage. A completed mutable child can change
the ledger, but the execution semantics preserves all installed images.
-/
namespace FormalEVM.IR.Auto.FrameProof.Remote
open EVM World World.Execution DSL.Fixed

variable {σ : Type} {j : State} {f : World.Frame} {p : Process}
  {req : Request} {target : Address} {held : Bool} {o : Option Outcome}
  {obs : List Observation} {Q : Postcondition σ} {prog : DSL.Fixed.Flow (Result σ)}

theorem Sent.child (site : Sent j f held obs req p target) (fits : j.depth+1 ≤ 1024) :
    Child j.ledger.code f.owner req (StaticRead.entry p target)
      (StaticRead.child p target (calldata req)) := by
  refine ⟨site.images,Nat.succ_pos _,?_,?_,site.address,rfl,site.owner,rfl,rfl,fun _ => rfl⟩
  · change p.journal.depth + 1 ≤ 1024; rw [site.depth]; exact fits
  · change (target == target || p.journal.warm target) = true
    simp

theorem Handles.totalAtDepth (h : Handles j f held Q obs prog o)
    (world : j.depth+1 ≤ 1024 → prog.Requests (Supported j.ledger.code f.owner)) : ∃ a, o = some a := by
  induction h with
  | exhausted | denied | returned => exact ⟨_,rfl⟩
  | deep _ full _ ih => exact ih (fun depth => False.elim (Nat.not_lt.mpr depth full))
  | unsupported site fits missing =>
    obtain ⟨_,ran⟩ := (world fits).1 (site.child fits)
    rw [missing] at ran; contradiction
  | answered _ fits _ _ _ ih => exact ih (fun _ => (world fits).2 _)

theorem Handles.total (h : Handles j f held Q obs prog o)
    (world : prog.Requests (Supported j.ledger.code f.owner)) : ∃ a, o = some a :=
  h.totalAtDepth (fun _ => world)

theorem Receipt.total (h : Receipt j f held Q prog)
    (world : prog.Requests (Supported j.ledger.code f.owner)) (gas : Nat) :
    ∃ a, run j {f with gas} = some a := (h gas).total world

theorem keepImages {images : Images} {a : Outcome}
    (installed : j.ledger.code = images) (ran : run j f = some a) :
    a.pending.ledger.code = images :=
  (watchRun (protect := fun _ _ _ => True) (fun _ _ => trivial) installed ran).2.2

namespace Sequence

variable {entry : State} {kind : Kind}

theorem Sent.child (site : Sent j f obs req p target kind) (fits : j.depth+1 ≤ 1024) :
    Child j.ledger.code f.owner req (kind.entry p target) (kind.child p target req) := by
  obtain ⟨_,_,_,_,point,_⟩ := site.before
  have images : p.journal.ledger.code = j.ledger.code := by rw [point.ledger]; rfl
  have room : p.journal.depth + 1 ≤ 1024 := by rw [point.depth]; exact fits
  have warm : (target == target || p.journal.warm target) = true := by simp
  cases kind with
  | read =>
    exact ⟨images,Nat.succ_pos _,room,warm,site.address,rfl,point.owner,rfl,rfl,fun _ => rfl⟩
  | move mode =>
    refine ⟨images,Nat.succ_pos _,room,warm,site.address,rfl,point.owner,rfl,rfl,?_⟩
    intro view
    obtain ⟨_,_,_,_,_,_,call⟩ := site.site
    have hv := call.typed
    simp [Token.valid,view] at hv

theorem Sent.images_after {a : Outcome} (site : Sent j f obs req p target kind)
    (fits : j.depth+1 ≤ 1024)
    (actual : run (kind.entry p target) (kind.child p target req) = some a) :
    (kind.after j f a).ledger.code = j.ledger.code := by
  have same := keepImages (site.child fits).imagesEq actual
  cases kind with
  | read => rfl
  | move => exact same

theorem Handles.totalAtDepth (h : Handles entry f Q j obs prog o)
    (world : j.depth+1 ≤ 1024 → prog.Requests (Supported j.ledger.code f.owner)) : ∃ a, o = some a := by
  induction h with
  | exhausted | denied | explained | returned => exact ⟨_,rfl⟩
  | deep _ full _ ih => exact ih (fun depth => False.elim (Nat.not_lt.mpr depth full))
  | unsupported site fits missing =>
    obtain ⟨_,ran⟩ := (world fits).1 (site.child fits)
    rw [missing] at ran; contradiction
  | answered site fits actual _ _ ih =>
    apply ih
    intro _
    rw [site.images_after fits actual]
    exact (world fits).2 _

theorem Handles.total (h : Handles entry f Q j obs prog o)
    (world : prog.Requests (Supported j.ledger.code f.owner)) : ∃ a, o = some a :=
  h.totalAtDepth (fun _ => world)

theorem Receipt.total (h : Receipt j f Q prog)
    (world : prog.Requests (Supported j.ledger.code f.owner)) (gas : Nat) :
    ∃ a, run j {f with gas} = some a := (h gas).total world

end Sequence
end FormalEVM.IR.Auto.FrameProof.Remote

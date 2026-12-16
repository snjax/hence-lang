import FormalEVM.IR.Auto.Batch.PairWrites
import FormalEVM.IR.Auto.Batch.Meaning
import FormalEVM.IR.Auto.Effect

/-! Transfer representation across Fixed storage effects. The prefix lies
below every table key. Only a write to a pair requires separation inside
the scope of tracked pairs. -/
namespace FormalEVM.IR.Auto.Batch.PairState
open EVM FrameProof

variable {σ : Type}

def Represents (live : LP.Scope) (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat)
    (a : σ) (s : Storage.State) : Prop :=
  Fits slots a s ∧ ∀ x y, live x y → s.current (LP.limit x y) = pairs a x y

namespace Represents
variable {live : LP.Scope} {slots : σ → List Nat} {pairs : σ → Nat → Nat → Nat}
    {a b : σ} {s t : Storage.State}

private theorem ofOverlay {base : Nat → Nat}
    (change : t.current = overlay (slots b) base) (size : (slots b).length ≤ 2^161)
    (table : ∀ x y, live x y → base (LP.limit x y) = pairs b x y) :
    Represents live slots pairs b t := by
  refine ⟨Coverage.Applied.fits (s := {current := base}) change, ?_⟩
  intro x y xy
  rw [change, PairWrites.readAbove _ _ _ _ size]
  exact table x y xy

theorem initial (image : Timed.Exact (slots a) s) (zero : pairs a = fun _ _ => 0)
    (size : (slots a).length ≤ 2^161) : Represents live slots pairs a s :=
  ofOverlay image size (fun x y _ => by rw [zero])

theorem same (h : Represents live slots pairs a s) (eq : t.current = s.current) :
    Represents live slots pairs a t := by
  unfold Represents Fits at *
  rwa [eq]

theorem regular (h : Represents live slots pairs a s) (same : pairs b = pairs a)
    (change : Coverage.Applied slots s b t) (size : (slots b).length ≤ 2^161) :
    Represents live slots pairs b t :=
  ofOverlay change size (by rw [same]; exact h.2)

theorem write {key : Nat × Nat} (h : Represents live slots pairs a s)
    (sep : LP.Separate live) (active : live key.1 key.2)
    (change : PairWrites.effect slots pairs key a b s t) (size : (slots b).length ≤ 2^161) :
    Represents live slots pairs b t := by
  apply ofOverlay change.2 size
  intro x y xy
  have matchKey : LP.limit x y = LP.limit key.1 key.2 ↔ x = key.1 ∧ y = key.2 :=
    ⟨sep xy active, by rintro ⟨rfl,rfl⟩; rfl⟩
  simp only [assign, matchKey, h.2 x y xy]
  exact (congrFun (congrFun change.1 x) y).symm

end Represents
end FormalEVM.IR.Auto.Batch.PairState

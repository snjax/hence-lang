import FormalEVM.IR.Auto.Batch.PairScope
import FormalEVM.IR.Auto.Batch.Apart

/-! Discharge client obligations once at link time. The scoped case still
requires each invocation to stay within the proved key set. Distinctness
is checked separately for each pair of constructor fields. -/
namespace FormalEVM.IR.Auto.Batch.Asset
open EVM World.Execution DSL.Fixed Timed

inductive Domain where
  | manual
  | scalar
  | scoped (requests : List PairScope.Request)

variable {σ : Type} {ds : List (Endpoint σ)} {r w : List Nat}
    {calls : List Invocation} {domain : Domain}

def Domain.Valid (domain : Domain) (ds : List (Endpoint σ)) (r w : List Nat) : Prop :=
  match domain with
  | .manual => True
  | .scalar => r = [] ∧ w = []
  | .scoped qs => PairScope.Covered ds r w qs

def Domain.Allows (domain : Domain) (ds : List (Endpoint σ)) (r w : List Nat)
    (calls : List Invocation) : Prop :=
  match domain with
  | .manual => ∃ live, LP.Separate live ∧ ∀ i ∈ calls, PairHistory.Covers ds r w live i.frame
  | .scalar => True
  | .scoped qs => ∀ i ∈ calls, PairScope.Within ds r w qs i.frame

theorem Domain.Valid.cover (ok : domain.Valid ds r w) (inputs : domain.Allows ds r w calls) :
    ∃ live, LP.Separate live ∧ ∀ i ∈ calls, PairHistory.Covers ds r w live i.frame := by
  cases domain with
  | manual => exact inputs
  | «scoped» _ => exact PairScope.Covered.within ok inputs
  | scalar =>
    obtain ⟨rfl,rfl⟩ := ok
    refine ⟨fun _ _ => False, fun _ _ _ _ h => h.elim, ?_⟩
    simp [PairHistory.Covers,FrameProof.pick]

def Distinct (ctor : Constructor σ) (x y : σ → Nat) (checked : Bool) : Prop :=
  if checked then Initially ctor (fun a => x a ≠ y a) else True

theorem Distinct.resolve {ctor : Constructor σ} {x y : σ → Nat} {checked : Bool}
    {a : σ} {X Y : World.Address} {req args}
    (ok : Distinct ctor x y checked) (initial : invoke ctor req args = .done a)
    (hx : x a = X.val) (hy : y a = Y.val) (given : checked = false → X ≠ Y) : X ≠ Y := by
  cases checked with
  | false => exact given rfl
  | true =>
    change Initially ctor (fun a => x a ≠ y a) at ok
    intro same
    exact ok _ _ _ initial (hx.trans ((congrArg (·.val) same).trans hy.symm))

end FormalEVM.IR.Auto.Batch.Asset

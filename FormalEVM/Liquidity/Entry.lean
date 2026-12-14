import FormalEVM.Liquidity.Guard
import FormalEVM.Liquidity.Dispatch

namespace FormalEVM.Liquidity
open World World.Execution World.Calls
set_option maxRecDepth 12000
attribute [local irreducible] arg body

variable {j : State} {f : Frame} {m : Method}

def point (j : State) (f : Frame) (cost : Nat) (cpu : EVM.Frame) : Process :=
  {env := {f with gas := f.gas - cost}, cpu, journal := j}

def Free (j : State) (f : Frame) := j.ledger.state.transient f.owner 0 = 0

private theorem through {cost : Nat} {cpu : EVM.Frame}
    (installed : j.ledger.code f.codeAt = code)
    (free : Free j f) (zero : f.value = 0)
    (path : EVM.Path code (Pure.input f) router.start cost cpu) :
    (120 + cost ≤ f.gas → Path (start j f) (point j f (120 + cost) cpu)) ∧
    (f.gas < 120 + cost → eval j (start j f) = some ⟨j,.exception,0,[]⟩) := by
  let p := dispatch j f
  have segment : EVM.Path (image p) (Pure.input p.env) p.cpu cost cpu := by
    rw [show image p = code from installed]
    exact path
  by_cases small : f.gas < 120
  · exact ⟨by omega, fun _ => unlocked_short installed free zero small⟩
  have prefixPath := unlocked installed free zero (Nat.le_of_not_gt small)
  constructor
  · intro enough
    have qs := Path.pure segment (by change cost ≤ f.gas - 120; omega)
    apply prefixPath.trans
    simpa only [next,p,dispatch,point,Nat.sub_sub] using qs
  · intro low
    exact prefixPath _ _ (pure_short segment (by change f.gas - 120 < cost; omega) j)

def entryCost (m : Method) := 120 + fee m
def beginBody (j : State) (f : Frame) (m : Method) :=
  point j f (entryCost m) (body (Pure.input f) m)

theorem enter (installed : j.ledger.code f.codeAt = code)
    (free : Free j f) (ok : Decodes m (Pure.input f)) :
    (entryCost m ≤ f.gas → Path (start j f) (beginBody j f m)) ∧
    (f.gas < entryCost m → eval j (start j f) = some ⟨j,.exception,0,[]⟩) :=
  through installed free ok.1 (decoded ok)

private theorem rejectPath (i : EVM.Input) (s : List Nat) (small : s.length ≤ 1) :
    EVM.Path code i ⟨reject,s,[]⟩ 5 ⟨61,0::0::s,[]⟩ := by
  refine EVM.Path.first (g := 1) (b := ⟨59,s,[]⟩) (by rfl) (by simp; omega) ?_
  refine EVM.Path.first (g := 2) (b := ⟨60,0::s,[]⟩) (by rfl) (by simp; omega) ?_
  exact EVM.Path.first (g := 2) (b := ⟨61,0::0::s,[]⟩) (by rfl) (by simp; omega) (.refl _)

/-- The original journal is restored. No external frame has been entered.
    This includes a dirty address, short header, unknown method, nonzero
    value and any entry attempted while the lock is held. -/
theorem rejected (native : precompile f.codeAt = false)
    (installed : j.ledger.code f.codeAt = code)
    (bad : ¬ Free j f ∨ ∀ m, ¬ Decodes m (Pure.input f)) :
    ∃ cost, run j f =
      if f.gas < cost then some ⟨j,.exception,0,[]⟩
      else some ⟨j,.reverted [],f.gas-cost,[]⟩ := by
  simp only [run,native,Bool.false_eq_true,↓reduceIte]
  by_cases stop : j.ledger.state.transient f.owner 0 ≠ 0 ∨ f.value ≠ 0
  · exact ⟨125,blocked installed stop⟩
  have free : Free j f := Classical.byContradiction (fun h => stop (.inl h))
  have zero : f.value = 0 := Classical.byContradiction (fun h => stop (.inr h))
  obtain ⟨paid,s,h,small⟩ := malformed (Pure.input f) zero (bad.resolve_left (fun no => no free))
  have path := through installed free zero (h.trans (rejectPath _ s small))
  refine ⟨120 + (paid + 5),?_⟩
  split
  · next low => exact path.2 low
  next enough =>
    let p := point j f (120 + (paid + 5)) ⟨61,0::0::s,[]⟩
    have finish := halt_pure (p := p) (revert := true) (cost := 0) (data := []) (by
      rw [show image p = code from installed]; rfl) (Nat.zero_le _)
    exact path.1 (Nat.le_of_not_gt enough) _ _ (halt finish j)

end FormalEVM.Liquidity

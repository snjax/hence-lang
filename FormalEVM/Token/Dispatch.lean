import FormalEVM.Token.Paths
import FormalEVM.Proof.Terminal

namespace FormalEVM.Token
open EVM

def fee (m : Method) := 40 + (preCost m + 10)

theorem routed (i : Input) (m : Method) (route : bucket (slot (sig i)) = some m) :
    Path code i {} (fee m) ⟨if Accepts m i then (header m).body else 48,[],[]⟩ := by
  have t := tablePath i
  have loc : entry (slot (sig i)) = (header m).start := by
    have eq : entry (slot (sig i)) = location (slot (sig i)) := locations ⟨_,index i⟩
    rw [eq,location,route]
  rw [loc] at t

  have h : Path code i ⟨(header m).body-1,[48,failed m i],[]⟩ 10
      ⟨if failed m i = 0 then (header m).body else 48,[],[]⟩ :=
    .cons (branch m i _) (by simp) (.refl _)
  have eq : (if failed m i = 0 then (header m).body else 48) =
      (if Accepts m i then (header m).body else 48) :=
    ite_congr (propext (checked m i)) (fun _ => rfl) (fun _ => rfl)
  rw [eq] at h
  exact t.trans ((guards m i).trans h)

/-- Reaches the selected body with an empty stack and untouched memory.
    The address arguments are checked at the beginning of the corresponding bodies. -/
theorem dispatched {i : Input} {m : Method} (ok : Accepts m i) :
    Path code i {} (fee m) ⟨(header m).body,[],[]⟩ := by
  have h := routed i m (selected ok)
  rwa [ite_eq_left ok] at h

def badFee : Option Method → Nat
  | some m => fee m + 5
  | none => 45

def rejectCost (i : Input) := badFee (bucket (slot (sig i)))

theorem rejectPath (i : Input) (s : List Nat) (mem : Bytes) (small : s.length ≤ 2) :
    Path code i ⟨48,s,mem⟩ 5 ⟨51,0::0::s,mem⟩ := by
  refine Path.first (g := 1) (b := ⟨49,s,mem⟩) (by rfl) (by simp; omega) ?_
  refine Path.first (g := 2) (b := ⟨50,0::s,mem⟩) (by rfl) (by simp; omega) ?_
  refine Path.first (g := 2) (b := ⟨51,0::0::s,mem⟩) (by rfl) (by simp; omega) (.refl _)

theorem rejectAt {i : Input} {s : List Nat} {paid : Nat} {mem : Bytes}
    (p : Path code i {} paid ⟨48,s,mem⟩) (small : s.length ≤ 2) (gas : Nat) :
    run code i gas = (Bill.mk (paid+5) true []).settle gas := by
  apply (p.trans (rejectPath i s mem small)).caller (c := 0)
  change Action.halt (expand mem 0 0) true (slice mem 0 0) = _
  simp [expand,slice]

theorem badBucket (i : Input) (bad : ∀ m, ¬ Accepts m i) (gas : Nat)
    (target : Option Method) (e : bucket (slot (sig i)) = target) :
    run code i gas = (Bill.mk (badFee target) true []).settle gas := by
  cases target with
  | none =>
    have loc : entry (slot (sig i)) = 48 := by
      have eq : entry (slot (sig i)) = location (slot (sig i)) := locations ⟨_,index i⟩
      rw [eq,location,e]
    have t := tablePath i
    rw [loc] at t
    exact rejectAt t (by simp) gas
  | some m =>
    have h := routed i m e
    rw [ite_eq_right (bad m)] at h
    exact rejectAt h (by simp) gas

/-- Full result for any header with an unknown selector, insufficient data
    or nonzero value. This covers all gas budgets including exhaustion. -/
theorem rejected (i : Input) (bad : ∀ m, ¬ Accepts m i) (gas : Nat) :
    run code i gas = (Bill.mk (rejectCost i) true []).settle gas :=
  badBucket i bad gas _ rfl

end FormalEVM.Token

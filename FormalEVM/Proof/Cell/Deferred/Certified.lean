import FormalEVM.Proof.Cell.Deferred.Update
import FormalEVM.Proof.Cell.Tight.Certified
import FormalEVM.Proof.Cell.Strict

namespace FormalEVM.Proof.Cell.Deferred
open EVM
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

def prices (compact mixed : Bool) : Prices :=
  if compact then { Tight.prices false with updateCost := 77 + gateCost mixed + 18, late := true }
  else { standard with updateCost := 68 + gateCost mixed + 18, late := true }

variable {compact mixed : Bool} {r w fee peak : Nat} {m : DSL.Method} {b : Bytes}

theorem run (fr : r < 2^32) (fw : w < 2^32) (diff : r ≠ w)
    (valid : if compact then r % 256 ≠ 0 ∧ (r ^^^ w) < 2^32 ∧
                26 ∈ jumpdests (runtime compact mixed r w b) ∧
                30 ∈ jumpdests (runtime compact mixed r w b)
              else peak < 1024 ∧ 39 ∈ jumpdests (runtime compact mixed r w b) ∧
                43 ∈ jumpdests (runtime compact mixed r w b))
    (inline : InlineLast mixed m b fee peak)
    (i : Input) (e : Storage.Env) (gas : Nat) (s : Storage.State)
    (word : read 4 i.data = w → i.value = 0 ∧ 36 ≤ i.data.length → s.current 0 < modulus) :
    Storage.run (runtime compact mixed r w b) i e gas s =
      receipt (prices compact mixed) r w m.result fee i e gas s := by
  cases compact
  · rw [ite_eq_right (by decide)] at valid
    obtain ⟨peakOk,reject,setter⟩ := valid
    let body := b ++ suffix mixed 39
    refine Cell.dispatch (b := body) fr fw reject setter i e gas s ⟨rfl,rfl,rfl⟩ ?_ word
    intro p small
    have head := Storage.join (Storage.Path.ofPure (p.trans (Cell.beforeWrite r w body i)))
      (Cell.loadUpdate r w body i e s)
    exact update (cost := 68) (pre := Cell.front r w) (dest := 39) (stk := [sig i])
      (Cell.rejected r w body i) reject (by simp) head inline (by simp; omega) small gas
  · rw [ite_eq_left rfl] at valid
    obtain ⟨nz,xorOk,reject,setter⟩ := valid
    let body := b ++ suffix mixed 26
    refine Tight.dispatch (b := body) fr xorOk nz diff reject setter i e gas s ⟨rfl,rfl,rfl⟩ ?_ word
    intro p small
    have head := Storage.join (Storage.Path.ofPure (p.trans (Tight.beforeWrite r w body i)))
      (Tight.loadUpdate r w body i e s)
    exact update (cost := 77) (pre := Tight.front r w) (dest := 26) (stk := [])
      (Tight.rejected r w body i) reject (by simp) head inline (by simpa using inline.fits.2) small gas

abbrev Certified (compact mixed : Bool) := Package (prices compact mixed)

theorem certify {c : DSL.Contract} {init rt fragment : Bytes}
    {intrinsic paid cost readSelector updateSelector : Nat}
    {slot viewName updateName : String} {guarded : Bool}
    (shape : DSL.Cell.Shape c slot viewName updateName m.result guarded)
    (inlined : InlineLast mixed m fragment fee peak)
    (check : readSelector = methodID (viewName ++ "()") ∧
      updateSelector = methodID (updateName ++ "(uint256)") ∧ readSelector ≠ updateSelector ∧
      guarded = false ∧ rt = runtime compact mixed readSelector updateSelector fragment ∧
      if compact then readSelector % 256 ≠ 0 ∧ (readSelector ^^^ updateSelector) < 2^32 ∧
        26 ∈ jumpdests rt ∧ 30 ∈ jumpdests rt
      else peak < 1024 ∧ 39 ∈ jumpdests rt ∧ 43 ∈ jumpdests rt)
    (creation : ∀ i gas, EVM.run init i gas = (Proof.boot rt cost i).settle gas)
    (amounts : init.length ≤ 49152 ∧ EVM.Deployment.validCode rt = true ∧
      EVM.Deployment.base init = intrinsic ∧ intrinsic + cost + EVM.Deployment.deposit rt = paid) :
    Certified compact mixed c init rt intrinsic paid fee := by
  obtain ⟨rfl,rfl,distinct,rfl,rfl,ok⟩ := check
  exact package (m := m) shape distinct (by cases compact <;> cases mixed <;> decide)
    (fun _ => ⟨rfl,by cases compact <;> cases mixed <;> decide⟩)
    (run (methodID_lt _) (methodID_lt _) distinct ok inlined) creation amounts

end FormalEVM.Proof.Cell.Deferred

import FormalEVM.Proof.Cell.Certified
import FormalEVM.Proof.Cell.Tight.Dispatch
import FormalEVM.Proof.Cell.Tight.Update

namespace FormalEVM.Proof.Cell.Tight
open EVM
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

variable {plain : Bool} {m : DSL.Method} {fee peak r w : Nat} {b : Bytes}

/-- Exact classification despite reading a zero-padded word before checking
    size. The selector proof is required independently of the heuristic. -/
theorem dispatch {p : Prices} {expr : DSL.Expr} (fr : r < 2^32) (fw : (r ^^^ w) < 2^32) (nz : r % 256 ≠ 0) (diff : r ≠ w)
    (reject : 26 ∈ jumpdests (image r w b)) (setter : 30 ∈ jumpdests (image r w b))
    (i : Input) (e : Storage.Env) (gas : Nat) (s : Storage.State)
    (charges : p.viewCost = 61 ∧ p.short = 74 ∧ p.miss = (fun r i => if sig i = r then 53 else 74))
    (update : Path (image r w b) i {} 69 ⟨47,[],[]⟩ → s.current 0 < modulus →
      Storage.run (image r w b) i e gas s = answer p s e fee gas expr i)
    (word : read 4 i.data = w → i.value = 0 ∧ 36 ≤ i.data.length → s.current 0 < modulus) :
    Storage.run (image r w b) i e gas s = receipt p r w expr fee i e gas s := by
  have first := route i fr setter
  unfold receipt
  rw [charges.1,charges.2.1]
  by_cases hit : sig i = r
  · have enough := full nz hit
    have zero : tag r i = 0 := (xor_zero _ _).mpr hit.symm
    rw [ite_eq_left hit,zero] at first
    have path := first.trans (readGate i reject)
    rw [ite_eq_right (show read 4 i.data ≠ w from fun h => diff (hit.symm.trans h))]
    by_cases paid : i.value = 0
    · rw [ite_eq_left paid] at path
      rw [ite_eq_left ⟨paid,enough,hit⟩]
      exact readResult path s e gas
    · rw [ite_eq_right paid] at path
      rw [ite_eq_right (fun h => paid h.1)]
      have cost : p.miss r i = 53 := by rw [charges.2.2]; exact ite_eq_left hit
      rw [cost]
      exact abort (Storage.Path.ofPure path) (by simp) gas
  · rw [ite_eq_right hit] at first
    have path := first.trans (writeGate i fw reject)
    have gate : fault w i = 0 ↔ read 4 i.data = w ∧ (i.value = 0 ∧ 36 ≤ i.data.length) := by
      simp only [fault,Nat.or_eq_zero_iff,flag_zero,xor_zero,sig,Nat.not_lt]
      exact ⟨fun h => ⟨h.2.2.symm,h.1,h.2.1⟩,fun h => ⟨h.2.1,h.2.2,h.1.symm⟩⟩
    by_cases ok : fault w i = 0
    · rw [ite_eq_left ok] at path
      obtain ⟨write,funded⟩ := gate.mp ok
      rw [ite_eq_left write,ite_eq_left funded]
      exact update path (word write funded)
    · rw [ite_eq_right ok] at path
      have denied := abort (Storage.Path.ofPure path) (by simp) gas (s := s) (e := e)
      split
      next write =>
        rw [ite_eq_right (fun h => ok (gate.mpr ⟨write,h⟩))]
        exact denied
      · rw [ite_eq_right (fun h => hit h.2.2)]
        have cost : p.miss r i = 74 := by rw [charges.2.2]; exact ite_eq_right hit
        rw [cost]
        exact denied

theorem run (fr : r < 2^32) (fw : (r ^^^ w) < 2^32) (nz : r % 256 ≠ 0) (diff : r ≠ w)
    (reject : 26 ∈ jumpdests (runtime plain r w b)) (setter : 30 ∈ jumpdests (runtime plain r w b))
    (inline : InlineResult plain m b fee peak)
    (i : Input) (e : Storage.Env) (gas : Nat) (s : Storage.State)
    (word : read 4 i.data = w → i.value = 0 ∧ 36 ≤ i.data.length → s.current 0 < modulus) :
    Storage.run (runtime plain r w b) i e gas s = receipt (prices plain) r w m.result fee i e gas s := by
  exact dispatch fr fw nz diff reject setter i e gas s ⟨rfl,rfl,rfl⟩
    (fun path valid => updated path reject inline s valid e gas) word

abbrev Certified (plain : Bool) := Package (prices plain)

theorem certify {c : DSL.Contract} {init rt fragment : Bytes}
    {intrinsic paid cost readSelector updateSelector : Nat}
    {slot viewName updateName : String} {guarded : Bool}
    (shape : DSL.Cell.Shape c slot viewName updateName m.result guarded)
    (inlined : InlineResult plain m fragment fee peak)
    (check : readSelector = methodID (viewName ++ "()") ∧
      updateSelector = methodID (updateName ++ "(uint256)") ∧ readSelector ≠ updateSelector ∧
      readSelector % 256 ≠ 0 ∧ (readSelector ^^^ updateSelector) < 2^32 ∧
      rt = runtime plain readSelector updateSelector fragment ∧
      26 ∈ jumpdests rt ∧ 30 ∈ jumpdests rt)
    (creation : ∀ i gas, EVM.run init i gas = (Proof.boot rt cost i).settle gas)
    (amounts : init.length ≤ 49152 ∧ EVM.Deployment.validCode rt = true ∧
      EVM.Deployment.base init = intrinsic ∧ intrinsic + cost + EVM.Deployment.deposit rt = paid) :
    Certified plain c init rt intrinsic paid fee := by
  obtain ⟨rfl,rfl,distinct,nz,fw,rfl,reject,setter⟩ := check
  exact package (m := m) shape distinct (by change 61 ≤ 20000; decide)
    (by intro h; cases h)
    (run (methodID_lt _) fw nz distinct reject setter inlined) creation amounts

end FormalEVM.Proof.Cell.Tight

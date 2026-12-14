import FormalEVM.Proof.Account.Deferred.Update
import FormalEVM.Proof.Account.Backend

namespace FormalEVM.Proof.Account.Deferred
open EVM
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

def prices (mixed : Bool) : Prices :=
  ⟨106,65 + gateCost mixed + 18,fun _ _ => 99,68,true,none⟩

variable {mixed : Bool} {r w fee peak : Nat} {m : DSL.Method} {b : Bytes}

theorem run (fr : r < 2^32) (fw : w < 2^32)
    (reject : 49 ∈ jumpdests (runtime mixed r w b))
    (setter : 53 ∈ jumpdests (runtime mixed r w b))
    (inline : Cell.Deferred.InlineLast mixed m b fee peak)
    (i : Input) (e : Storage.Env) (gas : Nat) (s : Storage.State)
    (word : read 4 i.data = w → i.value = 0 ∧ 36 ≤ i.data.length → s.current e.caller < modulus) :
    Storage.run (runtime mixed r w b) i e gas s =
      receipt (prices mixed) r w m.result fee i e gas s := by
  let body := b ++ suffix mixed 49
  refine Account.dispatch (fused := false) (gate := [0x33,0x54]) (b := body) fr fw reject setter i e gas s ⟨rfl,rfl,rfl⟩ ?_ word
  intro p small
  have head := Storage.join (Storage.Path.ofPure p) (loadUpdate r w body i e s)
  rw [← Nat.add_assoc] at head
  have fail : Cell.Deferred.Reject (front r w ++ body) i 49 := by
    rw [show front r w ++ body = image r w ([0x33,0x54] ++ body) from List.append_assoc _ _ _]
    exact rejected r w ([0x33,0x54] ++ body) i
  exact update (cost := 65) (pre := front r w) (dest := 49) (stk := [])
    fail reject (by decide) head inline (by simpa using inline.fits.2) small gas

abbrev Certified (mixed : Bool) := Package (prices mixed)

theorem certify {c : DSL.Contract} {init rt fragment : Bytes}
    {intrinsic paid cost readSelector updateSelector : Nat}
    {slot viewName updateName : String} {guarded : Bool}
    (shape : DSL.Account.Shape c slot viewName updateName m.result guarded)
    (late : guarded = false)
    (inlined : Cell.Deferred.InlineLast mixed m fragment fee peak)
    (check : readSelector = methodID (viewName ++ "(address)") ∧
      updateSelector = methodID (updateName ++ "(uint256)") ∧ readSelector ≠ updateSelector ∧
      rt = runtime mixed readSelector updateSelector fragment ∧
      49 ∈ jumpdests rt ∧ 53 ∈ jumpdests rt)
    (creation : ∀ i gas, EVM.run init i gas = (Proof.boot rt cost i).settle gas)
    (amounts : init.length ≤ 49152 ∧ EVM.Deployment.validCode rt = true ∧
      EVM.Deployment.base init = intrinsic ∧ intrinsic + cost + EVM.Deployment.deposit rt = paid) :
    Certified mixed c init rt intrinsic paid fee := by
  obtain ⟨rfl,rfl,distinct,rfl,reject,setter⟩ := check
  exact package (m := m) shape distinct (by change 106 ≤ 20000; decide)
    (by intro _; exact ⟨late,by unfold prices; dsimp; omega⟩)
    (.inr rfl) (run (methodID_lt _) (methodID_lt _) reject setter inlined) creation amounts

end FormalEVM.Proof.Account.Deferred

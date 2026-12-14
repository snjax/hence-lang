import FormalEVM.IR.Auto.Parameter.Load
import FormalEVM.IR.Auto.Parameter.Finish

namespace FormalEVM.IR.Auto.Parameter
open EVM Region

def receipt (c rt : Bytes) (key bits : Nat) (data : Bytes)
    (addr value gas : Nat) (access : Deployment.AccessList) : Deployment.Receipt :=
  let base := Deployment.base (c ++ data) + Deployment.accessFee access
  let n := EVM.read 32 data
  let s := Deployment.initial addr access
  let paid := 26 + loadFee rt.length + guardFee bits
  if 49152 < (c ++ data).length then .invalid
  else if value = 0 ∧ data.length = 32 then
    if n < 2^bits then
      Deployment.install gas base (base + spent paid key n s + Deployment.deposit rt)
        rt (s.store {} key n)
    else Deployment.reject gas base (base + (paid+5)) []
  else Deployment.reject gas base (base + (26+5)) []

/-- The fixed image is checked once. The classification covers every
    suffix, payment, transaction gas budget and access list. -/
theorem run {c rt : Bytes} {key bits : Nat} (ok : checked c rt key bits = true)
    (data : Bytes) (sender addr value gas : Nat) (access : Deployment.AccessList) :
    Deployment.run (c ++ data) sender addr value gas access =
      receipt c rt key bits data addr value gas access := by
  have site := locate ok data
  have dest := of_decide_eq_true (Bool.and_eq_true_iff.mp site.deny).2
  have pre := entry site.branch dest value
  simp only [List.length_append,Nat.add_left_cancel_iff] at pre
  unfold receipt
  dsimp only
  split
  · next full => simp only [Deployment.run,full,true_or,↓reduceIte]
  next small =>
    have size := Nat.le_of_not_gt small
    split
    · next valid =>
      rw [ite_eq_left valid] at pre
      obtain ⟨rfl,word⟩ := valid
      have path := (pre.trans (load site.load site.bytes word)).trans
        (screen (rt := rt) (data := data) site.check dest)
      split
      · next clean =>
        rw [ite_eq_left clean] at path
        exact save site.store path size site.valid site.deposit sender addr gas access
      · next dirty =>
        rw [ite_eq_right dirty] at path
        exact abortWithMemory site.deny (by simp) path size sender addr gas access
    · next invalid =>
      rw [ite_eq_right invalid] at pre
      exact Deployment.reversion size (abort site.deny (by simp) (Storage.Path.ofPure pre)) gas

end FormalEVM.IR.Auto.Parameter

import FormalEVM.EVM.Deployment
import FormalEVM.Proof.Segments

namespace FormalEVM.IR.Auto.Genesis
open EVM

variable {c rt : Bytes}

/-- When a write has a separate stipend guard, out of gas may occur at
    the write itself or at code deposit. The resulting receipt is identical. -/
theorem installed {sender addr paid need : Nat} {s : Storage.State}
    {access : Deployment.AccessList} {f : Frame}
    (small : c.length ≤ 49152) (valid : Deployment.validCode rt = true)
    (zero : s.refund = 0) (lim : need ≤ paid + Deployment.deposit rt)
    (path : Storage.Path c ⟨[],0⟩ {caller := sender,self := addr}
      {} (Deployment.initial addr access) paid need f s)
    (halt : step c ⟨[],0⟩ f = .halt 0 false rt) (gas : Nat) :
    Deployment.run c sender addr 0 gas access =
      Deployment.install gas (Deployment.base c + Deployment.accessFee access)
        (Deployment.base c + Deployment.accessFee access + paid + Deployment.deposit rt) rt s := by
  unfold Deployment.run Deployment.install
  simp only [Nat.not_lt_of_ge small,false_or]
  split
  · rfl
  have enough := path.cost_le_need
  rw [Storage.finish path (Storage.step_halt halt)]
  simp only [Nat.add_zero, Nat.max_eq_left path.cost_le_need, Bool.false_eq_true, ↓reduceIte]
  split
  · rw [ite_eq_left (by omega)]
    rfl
  rw [Deployment.finish,valid,zero]
  split
  · rw [ite_eq_right (by omega)]
    simp [Storage.cappedRefund]
    omega
  · next missing =>
      have h : ¬Deployment.deposit rt ≤ gas - (Deployment.base c + Deployment.accessFee access) - paid :=
        fun ok => missing ⟨rfl,ok⟩
      rw [ite_eq_left (by omega)]

end FormalEVM.IR.Auto.Genesis

import FormalEVM.Proof.LibraryABI

namespace FormalEVM.Proof.LibraryABI
open EVM

/-- Composition of straight-line certificates with arbitrary control flow.
    The witness counts instructions, never gas. -/
def Runs (rt : Bytes) (i : Input) (f : Frame) (paid : Nat) (b : Bill) : Prop :=
  ∃ n, replay rt i n paid f = some b

variable {rt : Bytes} {i : Input} {f t : Frame} {g paid : Nat} {b : Bill}

theorem Runs.next (edge : step rt i f = .next g t)
    (bound : 0 < g ∧ t.stack.length ≤ 1024) (rest : Runs rt i t (paid+g) b) :
    Runs rt i f paid b := by
  obtain ⟨n,h⟩ := rest
  exact ⟨n+1, (advance edge (by omega)).trans h⟩

theorem Runs.segment (p : Path rt i f g t) (rest : Runs rt i t (paid+g) b) :
    Runs rt i f paid b := by
  induction p generalizing paid with
  | refl => exact rest
  | cons h bounds _ ih => exact Runs.next h bounds (ih (by rw [Nat.add_assoc]; exact rest))

theorem Runs.stop {rev : Bool} {data : Bytes} (edge : step rt i f = .halt g rev data) :
    Runs rt i f paid ⟨paid+g,rev,data⟩ :=
  ⟨1,halt edge⟩

theorem Runs.runtime (h : Runs rt i {} 0 b) (gas : Nat) : run rt i gas = b.settle gas :=
  verified (Classical.choose_spec h) gas

theorem charge_correct {r : Row} {bad result : Nat} (out : r.method.output = .uint)
    (ok : Correct r.method.result (x i) (y i) bad result) :
    charge r i = if bad = 0 then ⟨r.success,false,write 32 result⟩ else ⟨r.failure,true,[]⟩ := by
  unfold charge output DSL.Method.outputValue
  rw [out,ok]
  by_cases h : bad = 0 <;> simp [h]

theorem test (i : Input) : i.value ||| flag (i.data.length < 68) = 0 ↔ allowed i := by
  simp only [Nat.or_eq_zero_iff,flag_zero,Nat.not_lt,allowed]

end FormalEVM.Proof.LibraryABI

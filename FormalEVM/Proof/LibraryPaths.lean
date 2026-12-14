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

def due (rs : List Row) (unknown : Nat) (i : Input) : Bill :=
  match find rs (read 4 i.data) with
  | some r => charge r i
  | none => ⟨unknown,true,[]⟩

theorem invoice_allowed {rs : List Row} {unknown invalid : Input → Nat} (ok : allowed i) :
    invoice rs invalid unknown i = due rs (unknown i) i := by
  rw [invoice,ite_eq_left ok]
  rfl

theorem Runs.choose {f : Nat → Frame} {r : Row} {rs : List Row} {unknown : Nat} {toPC skip : Frame}
    (edge : ∀ k, step rt i (f k) =
      if k = 0 then .next 10 skip else .next 10 toPC)
    (bounds : toPC.stack.length ≤ 1024 ∧ skip.stack.length ≤ 1024)
    (yes : Runs rt i toPC (paid+10) (charge r i))
    (no : Runs rt i skip (paid+10) (due rs unknown i)) :
    Runs rt i (f (flag (r.id = read 4 i.data))) paid (due (r::rs) unknown i) := by
  have h := edge (flag (r.id = read 4 i.data))
  by_cases hit : read 4 i.data = r.id
  · rw [ite_eq_right (fun he => (flag_zero _).mp he hit.symm)] at h
    rw [due,find,ite_eq_left hit]
    exact Runs.next h ⟨by decide,bounds.1⟩ yes
  · rw [ite_eq_left ((flag_zero _).mpr (Ne.symm hit))] at h
    rw [due,find,ite_eq_right hit]
    exact Runs.next h ⟨by decide,bounds.2⟩ no

end FormalEVM.Proof.LibraryABI

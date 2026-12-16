import FormalEVM.IR.Auto.ServiceDecoder

/-! A guarded prefix has a fixed price at its success continuation. A failed
    guard may cut the path short at any conditional branch. -/
namespace FormalEVM.IR.Auto.ServiceReplay
open EVM World.Execution

open scoped Classical in
noncomputable def TimedPath (code : Bytes) (d : Snapshot) (a : EVM.Frame) (ok : Prop)
    (finish reject : Nat) (stack : List Nat) (cost : Nat) (mem : Bytes := []) :=
  if ok then ReadPath code d a cost ⟨finish,stack,mem⟩
  else ∃ g ≤ cost, ∃ xs : List Nat, xs.length ≤ 1022 ∧ ReadPath code d a g ⟨reject,xs,mem⟩

namespace TimedPath

variable {c : Bytes} {d : Snapshot} {a b : EVM.Frame} {ok : Prop}
  {g cost pc reject y : Nat} {xs ys : List Nat} {mem : Bytes}

theorem first (p : ReadPath c d a g b) (bound : g ≤ cost)
    (q : TimedPath c d b ok pc reject xs (cost-g) mem) :
    TimedPath c d a ok pc reject xs cost mem := by
  unfold TimedPath at *
  split at q <;> rename_i h
  · rw [ite_eq_left h]
    exact p.first bound q
  · rw [ite_eq_right h]
    obtain ⟨t,le,z,room,rest⟩ := q
    exact ⟨g+t,by omega,z,room,p.trans rest⟩

theorem fork {test : Prop} [Decidable test]
    (short : ys.length ≤ 1022) (must : ok → test)
    (cont : test → TimedPath c d ⟨y,ys,mem⟩ ok pc reject xs cost mem) :
    TimedPath c d ⟨if test then y else reject,ys,mem⟩ ok pc reject xs cost mem := by
  split
  · exact cont ‹_›
  · rename_i h
    unfold TimedPath
    rw [ite_eq_right (mt must h)]
    exact ⟨0,Nat.zero_le _,ys,short,ReadPath.refl _⟩

theorem done (pass : ok) : TimedPath c d ⟨pc,xs,mem⟩ ok pc reject xs 0 mem := by
  unfold TimedPath
  rw [ite_eq_left pass]
  exact ReadPath.refl _

theorem forget (path : TimedPath c d a ok pc reject xs cost mem) :
    CheckedPath c d a ok pc reject xs mem := by
  unfold TimedPath at path
  unfold CheckedPath
  split at path <;> rename_i h
  · rw [ite_eq_left h]
    exact ⟨cost,path⟩
  · rw [ite_eq_right h]
    obtain ⟨g,_,rest⟩ := path
    exact ⟨g,rest⟩

end TimedPath
end FormalEVM.IR.Auto.ServiceReplay

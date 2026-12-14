import Pure

namespace FormalEVM.Bridge.Pure
open Ethereum (State UInt256)
open FormalEVM.EVM

variable {code : Bytes} {i : Input} {pc d c : Nat} {st : List Nat} {m : Bytes}

theorem map_cons {xs : List UInt256} {a : Nat} {as : List Nat}
    (eq : xs.map UInt256.toNat = a::as) :
    ∃ x t, xs = x::t ∧ x.toNat = a ∧ t.map UInt256.toNat = as := by
  cases xs with
  | nil => contradiction
  | cons x t => exact ⟨x,t,rfl,List.cons.inj eq⟩

/-- We compute both sets on the literal runtime. No hypothesis relating the
    two heterogeneous destination scanners enters an example's statement. -/
structure Destination (code : Bytes) (d : Nat) : Prop where
  valid : d ∈ jumpdests code
  accepted : (Ethereum.EVM.D_J ⟨code.toArray⟩ 0).contains (UInt256.ofNat d) = true

private theorem accepts {s : State} {x : UInt256} (installed : image s = code)
    (valid : Destination code d) (addr : x.toNat = d) :
    (Ethereum.EVM.D_J s.executionEnv.code 0).contains x = true := by
  have im : s.executionEnv.code = ⟨code.toArray⟩ := by
    apply ByteArray.eq_of_toList_eq
    exact installed
  have fit : UInt256.ofNat d = x := by
    rw [Word.eq_nat,← addr,UInt256.toNat_ofNat_of_lt (Word.fits _)]
  rw [im,← fit]
  exact valid.accepted

private theorem test (x : UInt256) : (x != (⟨0⟩ : UInt256)) = true ↔ x.toNat ≠ 0 := by
  constructor
  · exact fun h v => Ethereum.UInt256_bne_zero_eq_true_ne _ h ((Word.eq_nat _ _).mpr v)
  intro h
  cases eq : x != (⟨0⟩ : UInt256) with
  | false => exact False.elim (h ((Word.eq_nat _ _).mp (Ethereum.UInt256_bne_zero_eq_false_eq _ eq)))
  | true => rfl

theorem branchTransition (hit : code[pc]? = some 0x57) (valid : Destination code d)
    (height : st.length ≤ 1024) :
    Transition code i ⟨pc,d::c::st,m⟩ 10 ⟨if c = 0 then pc+1 else d,st,m⟩ := by
  intro s ready
  obtain ⟨pos,stack,mem⟩ := Frame.mk.inj ready.projected
  obtain ⟨x,u,hx,addr,u⟩ := map_cons stack
  obtain ⟨y,t,hy,cond,rest⟩ := map_cons u
  rw [hy] at hx
  have op : (image s)[(frame s).pc]? = some 0x57 := by
    rw [ready.installed,ready.projected]; exact hit
  have small := pcSmall (by rw [ready.installed]; exact ready.size) op
  let out := {advance s 10 t with machineState.pc :=
    if y != (⟨0⟩ : UInt256) then x else s.machineState.pc + (⟨1⟩ : UInt256)}
  refine ⟨out,?_,⟨ready.installed,ready.args,?_,ready.active,ready.size,ready.bound⟩,
    Ethereum.Sat256.subNat_toNat _ _,rfl,rfl,rfl⟩
  · rw [refStep,Ethereum.EVM.step_jumpi s (by unfold Ethereum.EVM.decode; rw [lookup op]; rfl),hx]
    have len : ¬ (x::y::t).length - 2 + 0 > 1024 := by
      rw [← rest, List.length_map] at height
      simp only [List.length_cons]; omega
    dsimp only
    rw [ite_eq_right (not_and.mpr (fun _ hn => hn (accepts ready.installed valid addr))),
      ite_eq_right len]
    rfl
  · simp only [frame,out,advance,rest,mem,test,cond]
    by_cases zero : c = 0
    · rw [ite_eq_left zero,ite_eq_right (not_not.mpr zero),Word.add,
        show (⟨1⟩ : UInt256).toNat = 1 from rfl,Nat.mod_eq_of_lt small,pos]
    · rw [ite_eq_right zero,ite_eq_left zero,addr]

theorem branch (hit : code[pc]? = some 0x57) (valid : Destination code d)
    (height : st.length ≤ 1024)
    (fall : Complete code i ⟨pc+1,st,m⟩) (taken : Complete code i ⟨d,st,m⟩) :
    Complete code i ⟨pc,d::c::st,m⟩ := by
  apply proceed (fee:=10) (b:=⟨if c = 0 then pc+1 else d,st,m⟩) _ ⟨by decide,height⟩
  · intros; exact branchTransition hit valid height
  · split <;> assumption
  · unfold step
    rw [hit]
    change (if c = 0 then Action.next 10 ⟨pc+1,st,m⟩ else
      if d ∈ jumpdests code then .next 10 ⟨d,st,m⟩ else .exception) = _
    rw [ite_eq_left valid.valid]
    split <;> rfl

theorem jumpTransition (hit : code[pc]? = some 0x56) (valid : Destination code d)
    (height : st.length ≤ 1024) :
    Transition code i ⟨pc,d::st,m⟩ 8 ⟨d,st,m⟩ := by
  intro s ready
  obtain ⟨pos,stack,mem⟩ := Frame.mk.inj ready.projected
  obtain ⟨x,t,hx,addr,rest⟩ := map_cons stack
  have op : (image s)[(frame s).pc]? = some 0x56 := by
    rw [ready.installed,ready.projected]; exact hit
  let out := {advance s 8 t with machineState.pc := x}
  refine ⟨out,?_,⟨ready.installed,ready.args,?_,ready.active,ready.size,ready.bound⟩,
    Ethereum.Sat256.subNat_toNat _ _,rfl,rfl,rfl⟩
  · rw [refStep,Ethereum.EVM.step_jump s (by unfold Ethereum.EVM.decode; rw [lookup op]; rfl),hx]
    have len : ¬ (x::t).length - 1 + 0 > 1024 := by
      rw [← rest, List.length_map] at height
      simp only [List.length_cons]; omega
    dsimp only
    rw [ite_eq_right (not_not.mpr (accepts ready.installed valid addr)),ite_eq_right len]
    rfl
  · simp only [frame,out,advance,rest,mem,addr]


theorem jump (hit : code[pc]? = some 0x56) (valid : Destination code d)
    (height : st.length ≤ 1024)
    (taken : Complete code i ⟨d,st,m⟩) : Complete code i ⟨pc,d::st,m⟩ := by
  apply proceed (fee:=8) (b:=⟨d,st,m⟩) _ ⟨by decide,height⟩ _ taken
  · unfold step; rw [hit]
    change (if d ∈ jumpdests code then Action.next 8 ⟨d,st,m⟩ else .exception) = _
    exact ite_eq_left valid.valid
  · intros; exact jumpTransition hit valid height

end FormalEVM.Bridge.Pure

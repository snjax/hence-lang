import FormalEVM.Proof.Inventory.Complement.Code

namespace FormalEVM.Proof.Inventory.Complement
open EVM IR.Region
open DSL.Inventory (Scheme Entry readOutcome)
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

variable {c : Bytes} {i : Input} {pc total x paid : Nat} {other : Bool}
    {s : Storage.State} {e : Storage.Env}

def readFee (s : Storage.State) (paid total : Nat) (other : Bool) :=
  paid + 2 + Storage.sloadCost (s.warm 0) + projectFee total other + 13

private theorem sendWord {v : Nat}
    (ok : sees c pc [.op 0x5f,.op 0x52,.lit 1 32,.op 0x5f,.op 0xf3] = true) :
    Path c i ⟨pc,[v,x],[]⟩ 13 ⟨pc+5,[0,32,x],write 32 v⟩ ∧
    step c i ⟨pc+5,[0,32,x],write 32 v⟩ = .halt 0 false (write 32 v) := by
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨a,b,⟨d,f⟩,j,z,_⟩ := ok
  constructor
  · refine Path.first (g := 2) (b := ⟨pc+1,[0,v,x],[]⟩) ?_ (by simp) ?_
    · simp only [step,a]
    refine Path.first (g := 6) (b := ⟨pc+2,[x],write 32 v⟩) ?_ (by simp) ?_
    · simp only [step,b]
      change Action.next 6 ⟨pc+2,[x],put [] 0 (write 32 v)⟩ = _
      have nonempty : write 32 v ≠ [] := by intro h; have len := congrArg List.length h; simp at len
      simp [put,slice,nonempty]
    refine Path.first (Steps.push1 d f) (by simp) ?_
    refine Path.first (g := 2) ?_ (by simp) (.refl _)
    simp only [step,j]
  · simp only [step,z]
    simp [expand,slice,List.take_of_length_le]
    <;> rfl

theorem readRun (ok : readCode c pc total other = true)
    (le : s.current 0 ≤ total) (fits : total < modulus)
    (p : Path c i {} paid ⟨pc,[x],[]⟩) (gas : Nat) :
    Storage.run c i e gas s =
      if gas < readFee s paid total other then (.exception,s)
      else (.done false (write 32 (project total other (s.current 0)))
        (gas-readFee s paid total other),s.touch 0) := by
  simp only [readCode,Bool.and_eq_true] at ok
  obtain ⟨⟨loadCode,proj⟩,endCode⟩ := ok
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at loadCode
  have zero : Path c i ⟨pc,[x],[]⟩ 2 ⟨pc+1,[0,x],[]⟩ := by
    refine Path.first (g := 2) ?_ (by simp) (.refl _)
    simp only [step,loadCode.1]
  have pre := Storage.join (Storage.Path.ofPure (s := s) (e := e) (p.trans zero))
    (load loadCode.2.1 (by simp))
  have middle := Storage.join pre (Storage.Path.ofPure (projectPath proj le fits (by simp)))
  obtain ⟨tail,halt⟩ := sendWord (i := i) (v := project total other (s.current 0)) (x := x) endCode
  exact Storage.stop (Storage.join middle (Storage.Path.ofPure tail)) (Storage.step_halt halt) gas

theorem handleRead {d : Scheme} {kept name field : String}
    (valid : d.Valid) (pair : Pair d kept)
    (h : Accepts d i ⟨name,.read field⟩)
    (p : Path c i {} paid ⟨pc,[sig i],[]⟩)
    (ok : readCode c pc d.total (decide (field ≠ kept)) = true) :
    Handles d (rep d kept) c i ⟨name,.read field⟩ := by
  intro e s st ev m
  have eq := projection (x := field) pair m (valid.supported _ h.1)
  let fee := readFee s paid d.total (decide (field ≠ kept))
  refine ⟨readOutcome (DSL.Inventory.get st field),st,s.touch 0,⟨fee,fee⟩,?_⟩
  refine ⟨fun o t => DSL.Inventory.read valid h.1 ev.1 m.2.1,
    ⟨m.1,m.2⟩,⟨rfl,fun _ _ => rfl⟩,rfl,Nat.le_refl _,Or.inl ⟨_,rfl⟩,?_⟩
  intro gas
  rw [readRun ok (bound pair m) valid.bound p gas,eq]
  rfl

end FormalEVM.Proof.Inventory.Complement

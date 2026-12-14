import FormalEVM.Proof.Inventory.Derived.Sum

namespace FormalEVM.Proof.Inventory.Derived
open EVM IR.Region
open DSL.Inventory (Scheme Entry readOutcome)
open _root_.FormalEVM.Proof.Inventory.Complement (projectEnd projectCode projectPath projectFee)
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

def readCode (c : Bytes) (pc total : Nat) (ks : List Nat) :=
  allCode c pc ks && projectCode c (allEnd pc ks) total true &&
    sees c (projectEnd (allEnd pc ks) total true) [.op 0x5f,.op 0x52,.lit 1 32,.op 0x5f,.op 0xf3]

def readFee (s : Storage.State) (paid total : Nat) (ks : List Nat) :=
  paid + allFee s ks + projectFee total true + 13

variable {c : Bytes} {i : Input} {pc total x paid : Nat} {ks : List Nat}
    {s : Storage.State} {e : Storage.Env}

theorem readRun (ok : readCode c pc total ks = true)
    (le : sum s ks ≤ total) (fits : total < modulus)
    (p : Path c i {} paid ⟨pc,[x],[]⟩) (gas : Nat) :
    Storage.run c i e gas s =
      if gas < readFee s paid total ks then (.exception,s)
      else (.done false (write 32 (total - sum s ks)) (gas-readFee s paid total ks),touched ks s) := by
  simp only [readCode,Bool.and_eq_true] at ok
  obtain ⟨⟨loadCode,proj⟩,endCode⟩ := ok
  have pre := Storage.join (Storage.Path.ofPure (s := s) (e := e) p)
    (allSlots loadCode (Nat.lt_of_le_of_lt le fits))
  have middle := Storage.join pre (Storage.Path.ofPure (projectPath proj le fits (by simp)))
  obtain ⟨tail,halt⟩ := sendWord (i := i) (v := total - sum s ks) (x := x) endCode
  exact Storage.stop (Storage.join middle (Storage.Path.ofPure tail)) (Storage.step_halt halt) gas

theorem handleRead {d : Scheme} {cfg : Config} {name : String}
    (ok : d.Valid) (valid : Valid d cfg)
    (h : Accepts d i ⟨name,.read cfg.hidden⟩)
    (p : Path c i {} paid ⟨pc,[sig i],[]⟩)
    (bytes : readCode c pc d.total (keys d cfg) = true) :
    Handles d (rep d cfg) c i ⟨name,.read cfg.hidden⟩ := by
  intro e s st ev m
  have conserved := conservation valid m
  have eq : d.total - sum s (keys d cfg) = DSL.Inventory.get st cfg.hidden := by omega
  let fee := readFee s paid d.total (keys d cfg)
  obtain ⟨same,keeps⟩ := unchanged m (keys d cfg)
  refine ⟨readOutcome (DSL.Inventory.get st cfg.hidden),st,touched (keys d cfg) s,⟨fee,fee⟩,?_⟩
  refine ⟨fun o t => DSL.Inventory.read ok h.1 ev.1 m.2.1,
    same,keeps,rfl,Nat.le_refl _,Or.inl ⟨_,rfl⟩,?_⟩
  intro gas
  rw [readRun bytes (by omega) ok.bound p gas,eq]
  rfl

end FormalEVM.Proof.Inventory.Derived

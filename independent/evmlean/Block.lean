import Step
import FormalEVM.EVM.Path

namespace FormalEVM.Bridge
open Ethereum (State UInt256)
open FormalEVM.EVM

/-- A local path decorated with the opcode/arity check at each instruction.
    Nothing about Xstep appears in a certificate. -/
inductive Block (code : Bytes) (i : Input) : Frame → Nat → Nat → Frame → Prop
  | refl (a) : Block code i a 0 0 a
  | cons {a b c g tail n}
      (eligible : Eligible code a)
      (edge : step code i a = .next g b)
      (bounds : 0 < g ∧ b.stack.length ≤ 1024)
      (rest : Block code i b n tail c) : Block code i a (n+1) (g+tail) c

variable {code : Bytes} {i : Input} {a b : Frame} {cost n : Nat}

theorem Block.path (p : Block code i a n cost b) : Path code i a cost b := by
  induction p with
  | refl => exact .refl _
  | cons _ edge bounds _ ih => exact .cons edge bounds ih

def reference (s : State) (fuel : Nat) :=
  Ethereum.EVM.X .cancun fuel (Ethereum.EVM.D_J s.executionEnv.code 0) s

private theorem failed {s : State} (h : refStep s = .error .OutOfGass) (fuel : Nat) :
    reference s (fuel+1) = .error .OutOfGass := by
  unfold refStep at h
  unfold reference
  rw [Ethereum.EVM.X]
  simp only [h,bind,Except.bind]

private theorem continued {s t : State} (h : refStep s = .ok (t,.none))
    (env : t.executionEnv = s.executionEnv) (fuel : Nat) :
    reference s (fuel+1) = reference t fuel := by
  unfold refStep at h
  unfold reference
  rw [Ethereum.EVM.X]
  simp only [h,bind,Except.bind]
  rw [← env]

/-- A chain of actual nonterminal Cancun transitions. -/
inductive Reached : State → Nat → State → Prop
  | stop (s) : Reached s 0 s
  | step {s t u : State} {k : Nat}
      (first : refStep s = .ok (t,.none))
      (rest : Reached t k u) : Reached s (k+1) u

/-- On success both interpreters consume the same gas and reach the same
    projected cut point, for any continuation fuel. On exhaustion both fail
    during this block, even when the continuation would be unsupported. -/
def Simulates (code : Bytes) (i : Input) (a : Frame) (n cost : Nat) (b : Frame)
    (s : State) : Prop :=
  if gas s < cost then
    ∀ fuel, drive code i (fuel+n) (gas s) a = .exception ∧
      reference s (fuel+n) = .error .OutOfGass
  else ∃ t : State, Reached s n t ∧ image t = code ∧ frame t = b ∧ gas t = gas s - cost ∧
    t.executionEnv = s.executionEnv ∧
    ∀ fuel, drive code i (fuel+n) (gas s) a = drive code i fuel (gas t) b ∧
      reference s (fuel+n) = reference t fuel

set_option maxHeartbeats 800000 in
theorem Block.transfer (p : Block code i a n cost b) (size : code.length < modulus)
    {s : State} (compiled : image s = code) (initial : frame s = a) :
    Simulates code i a n cost b s := by
  induction p generalizing s with
  | refl a =>
    unfold Simulates
    rw [ite_eq_right (Nat.not_lt_zero _)]
    exact ⟨s,.stop _,compiled,initial,rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩
  | @cons a b c g tail n ok edge bounds rest ih =>
    have localOk : Eligible (image s) (frame s) := by rwa [compiled,initial]
    obtain ⟨fee,st,localStep,external⟩ := aligned s i localOk
    rw [compiled,initial,edge] at localStep
    obtain ⟨rfl,rfl⟩ := Action.next.inj localStep
    have height : st.length ≤ 1024 := by simpa using bounds.2
    rw [ite_eq_right (Nat.not_lt.mpr height)] at external
    unfold Simulates
    by_cases low : gas s < g
    · rw [ite_eq_left (by omega)]
      rw [ite_eq_left low] at external
      intro fuel
      refine ⟨?_,failed external (fuel+n)⟩
      simp only [Nat.add_succ,drive,edge]
      rw [ite_eq_left (Or.inl low)]
    rw [ite_eq_right low] at external
    have small : s.machineState.pc.toNat + 1 < modulus := by
      obtain ⟨_,_,_,hit,_⟩ := localOk
      have lt := List.getElem?_eq_some_iff.mp hit
      have bound : s.machineState.pc.toNat < (image s).length := lt.choose
      rw [compiled] at bound
      exact Nat.lt_of_le_of_lt (Nat.succ_le_of_lt bound) size
    obtain ⟨project,spent⟩ := advanced (cost := g) (st := st) small
    have tailRun := ih (s := advance s g st) compiled project
    unfold Simulates at tailRun
    have paid := continued external rfl
    have nextLocal (fuel : Nat) : drive code i (fuel + (n+1)) (gas s) a =
        drive code i (fuel+n) (gas (advance s g st))
          ⟨s.machineState.pc.toNat+1,st.map UInt256.toNat,s.machineState.memory.data.toList⟩ := by
      simp only [Nat.add_succ,drive,edge]
      rw [ite_eq_right (not_or.mpr ⟨low,Nat.not_lt.mpr bounds.2⟩),spent]
      rfl
    split
    next short =>
      rw [ite_eq_left (by omega)] at tailRun
      intro fuel
      rw [nextLocal,show fuel+(n+1) = (fuel+n)+1 from rfl,paid]
      exact tailRun fuel
    next enough =>
      rw [ite_eq_right (by omega)] at tailRun
      obtain ⟨t,trace,imageT,frameT,gasT,envT,restT⟩ := tailRun
      refine ⟨t,.step external trace,imageT,frameT,?_,envT,?_⟩
      · rw [gasT,spent,Nat.sub_sub]
      · intro fuel
        rw [nextLocal,show fuel+(n+1) = (fuel+n)+1 from rfl,paid]
        exact restT fuel

end FormalEVM.Bridge

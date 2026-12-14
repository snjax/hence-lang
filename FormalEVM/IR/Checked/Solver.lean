import FormalEVM.IR.Checked.Contract
import FormalEVM.IR.Checked.Loop

/-! ABI and constructor for a checked iteration. Exact frame gas depends
    on the arguments, number of updates and first failing operation. -/
namespace FormalEVM.IR.Checked.Solver
open EVM
set_option maxRecDepth 10000

def bill (s : DSL.Checked.Solver) (plan : List Step) (i : Input) : Bill :=
  let n := s.names.length
  let a := Entry.args n i
  let paid := 49 + (4 + 6*n) + Loop.cost (37+4*n) 23 s.limit s.result plan a s.epsilon
  if Entry.valid s.selector n i then
    match s.eval a with
    | some x => ⟨paid+14,false,write 32 x⟩
    | none => ⟨paid+5,true,[]⟩
  else ⟨54,true,[]⟩

def routed (c : Bytes) (s : DSL.Checked.Solver) (plan : List Step) :=
  let n := s.names.length
  Entry.gate c s.selector n && Entry.prologue c n &&
  Entry.reply c && Region.reject c 23 &&
  Loop.block c (37+4*n) 23 n s.limit s.result plan s.epsilon

theorem runtime {c : Bytes} {s : DSL.Checked.Solver} {plan : List Step}
    (ok : routed c s plan = true) (i : Input) (fuel : Nat) :
    run c i fuel = (bill s plan i).settle fuel := by
  simp only [routed,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨gate,enter⟩,reply⟩,deny⟩,body⟩ := ok
  have begin := Entry.branch (i:=i) gate
  simp only [bill]
  split
  next yes =>
    rw [ite_eq_left yes] at begin
    have cert := body
    simp only [Loop.block,Bool.and_eq_true,decide_eq_true_eq] at cert
    have width := cert.1.1.1.2.2.2.2
    have count : (Entry.args s.names.length i).length = s.names.length := by simp [Entry.args]
    have path := begin.trans (Entry.enter enter (by omega))
    have part := Loop.sound (i:=i) (m:=[]) (tail:=[]) body count (Entry.words _ _)
      (label.valid (Bool.and_eq_true_iff.mp reply).1) (by simp)
    have eq : ∀ a, Loop.result s.limit s.result a s.epsilon = s.eval a := by intro a; cases a <;> rfl
    rw [eq] at part
    cases he : s.eval (Entry.args s.names.length i) with
    | none =>
      rw [he] at part
      obtain ⟨xs,room,rest⟩ := part
      exact Entry.failure deny room (path.trans rest) fuel
    | some x =>
      rw [he] at part
      exact Entry.success reply (path.trans part.2) fuel
  next no =>
    rw [ite_eq_right no] at begin
    exact Entry.failure deny (by simp) begin fuel

def validates (raw : List Nat) (rt : Bytes) (tag limit : Nat) (plan : List Step) : Bool :=
  match DSL.Checked.Solver.parse raw with
  | .error _ => false
  | .ok s => routed rt s plan && decide (tag = s.selector ∧ limit = s.limit)

open EVM.Deployment

structure Certified (raw : List Nat) (init rt : Bytes)
    (baseFee bootFee total tag limit : Nat) (plan : List Step) : Prop where
  creation : ∀ i fuel, EVM.run init i fuel = (Proof.boot rt bootFee i).settle fuel
  deployment : ∀ sender addr value fuel access,
    EVM.Deployment.run init sender addr value fuel access =
      if value = 0 then
        install fuel (baseFee + accessFee access) (total + accessFee access) rt (EVM.Deployment.initial addr access)
      else reject fuel (baseFee + accessFee access) (baseFee + 20 + accessFee access) []
  source : ∃ s, (DSL.Checked.Solver.parse raw).toOption = some s ∧ tag = s.selector ∧
    limit = s.limit ∧
    ∀ i fuel, EVM.run rt i fuel = (bill s plan i).settle fuel

theorem certify {raw : List Nat} {init rt : Bytes}
    {baseFee bootFee total tag limit : Nat} {plan : List Step}
    (creation : ∀ i fuel, EVM.run init i fuel = (Proof.boot rt bootFee i).settle fuel)
    (prices : init.length ≤ 49152 ∧ validCode rt = true ∧ base init = baseFee ∧
      baseFee + bootFee + deposit rt = total)
    (ok : validates raw rt tag limit plan = true) :
    Certified raw init rt baseFee bootFee total tag limit plan := by
  have initOnly := Proof.Deployment.ofBoot (c:={name:="",methods:=[]})
    (Proof.initSpec (by decide +kernel) rfl rfl rfl) creation prices
  refine ⟨creation,initOnly.receipt,?_⟩
  unfold validates at ok
  cases parsed : DSL.Checked.Solver.parse raw with
  | error _ => simp [parsed] at ok
  | ok s =>
    simp only [parsed,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨s,rfl,ok.2.1,ok.2.2,runtime ok.1⟩

end FormalEVM.IR.Checked.Solver

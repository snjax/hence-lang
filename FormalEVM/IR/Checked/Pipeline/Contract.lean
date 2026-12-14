import FormalEVM.IR.Checked.Contract
import FormalEVM.IR.Checked.Pipeline

/-! ABI and constructor for a checked pipeline. Exact frame gas depends
    on the arguments, number of updates and first failing operation. -/
namespace FormalEVM.IR.Checked.Pipeline
open EVM
set_option maxRecDepth 10000

def bill (s : DSL.Checked.Pipeline) (plan : Plan) (i : Input) : Bill :=
  let n := s.names.length
  let a := Entry.args n i
  let paid := 49 + (4 + 6*n) + cost (37+4*n) 23 s plan a
  if Entry.valid s.selector n i then
    match s.eval a with
    | some x => ⟨paid+14,false,write 32 x⟩
    | none => ⟨paid+5,true,[]⟩
  else ⟨54,true,[]⟩

def routed (c : Bytes) (s : DSL.Checked.Pipeline) (plan : Plan) :=
  let n := s.names.length
  Entry.gate c s.selector n && Entry.prologue c n &&
  Entry.reply c && Region.reject c 23 &&
  block c (37+4*n) 23 s plan

theorem runtime {c : Bytes} {s : DSL.Checked.Pipeline} {plan : Plan}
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
    simp only [block,Bool.and_eq_true,decide_eq_true_eq] at cert
    have width := cert.1
    have count : (Entry.args s.names.length i).length = s.names.length := by simp [Entry.args]
    have path := begin.trans (Entry.enter enter (by omega))
    have part := sound (i:=i) (m:=[]) (tail:=[]) body count (Entry.words _ _)
      (label.valid (Bool.and_eq_true_iff.mp reply).1) (by simp)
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

def validates (raw : List Nat) (rt : Bytes) (tag count : Nat) (plan : Plan) : Bool :=
  match DSL.Source.Pipeline.parse raw with
  | .error _ => false
  | .ok s => routed rt s plan && decide (tag = s.selector ∧ count = s.stages.length)

open EVM.Deployment

structure Certified (raw : List Nat) (init rt : Bytes)
    (baseFee bootFee total tag count : Nat) (plan : Plan) : Prop where
  creation : ∀ i fuel, EVM.run init i fuel = (Proof.boot rt bootFee i).settle fuel
  deployment : ∀ sender addr value fuel access,
    EVM.Deployment.run init sender addr value fuel access =
      if value = 0 then
        install fuel (baseFee + accessFee access) (total + accessFee access) rt (EVM.Deployment.initial addr access)
      else reject fuel (baseFee + accessFee access) (baseFee + 20 + accessFee access) []
  source : ∃ s, (DSL.Source.Pipeline.parse raw).toOption = some s ∧ tag = s.selector ∧
    count = s.stages.length ∧
    ∀ i fuel, EVM.run rt i fuel = (bill s plan i).settle fuel

theorem certify {raw : List Nat} {init rt : Bytes}
    {baseFee bootFee total tag count : Nat} {plan : Plan}
    (creation : ∀ i fuel, EVM.run init i fuel = (Proof.boot rt bootFee i).settle fuel)
    (prices : init.length ≤ 49152 ∧ validCode rt = true ∧ base init = baseFee ∧
      baseFee + bootFee + deposit rt = total)
    (ok : validates raw rt tag count plan = true) :
    Certified raw init rt baseFee bootFee total tag count plan := by
  have initOnly := Proof.Deployment.ofBoot (c:={name:="",methods:=[]})
    (Proof.initSpec (by decide +kernel) rfl rfl rfl) creation prices
  refine ⟨creation,initOnly.receipt,?_⟩
  unfold validates at ok
  cases parsed : DSL.Source.Pipeline.parse raw with
  | error _ => simp [parsed] at ok
  | ok s =>
    simp only [parsed,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨s,rfl,ok.2.1,ok.2.2,runtime ok.1⟩

end FormalEVM.IR.Checked.Pipeline

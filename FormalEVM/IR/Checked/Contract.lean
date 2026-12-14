import FormalEVM.DSL.Checked.Source
import FormalEVM.IR.Checked.Entry
import FormalEVM.Proof.Deployment

namespace FormalEVM.DSL.Checked.Source

def signature (s : Source) : DSL.Signature :=
  ⟨s.method,List.replicate s.names.length .uint,.uint,.pure⟩

def abi (s : Source) : DSL.Interface := {functions := [s.signature]}

def selector (s : Source) := EVM.methodID s.signature.canonical

end FormalEVM.DSL.Checked.Source

namespace FormalEVM.IR.Checked
open DSL.Checked (Source)
open EVM
set_option maxRecDepth 10000

/-- Full successful path fee, exclusive of transaction intrinsic gas.
    On faults the first failing operator determines the actual price. -/
def full (p : List Op) : Nat := (p.map (Op.fee 23)).sum

theorem paid {p : List Op} {a xs : List Nat} (ok : Ops.run p a = some xs) :
    Ops.gas 23 p a = full p := by
  induction p generalizing a with
  | nil => rfl
  | cons op p ih =>
    simp only [Ops.run,Op.run_eq] at ok
    obtain ⟨ys,run,finish⟩ := Option.bind_eq_some_iff.mp ok
    simp [Ops.gas,run,ih finish,full]

def successFrame (n : Nat) (plan : List Step) :=
  49 + (4 + 6*n) + (1 + (full (plan.map Step.op) + 11)) + 14

def bill (s : Source) (plan : List Step) (i : Input) : Bill :=
  let n := s.names.length
  let a := Entry.args n i
  if Entry.valid s.selector n i then
    match s.result.eval a with
    | some x => ⟨successFrame n plan,false,write 32 x⟩
    | none => ⟨49 + (4 + 6*n) + gas 23 s.result plan a + 5,true,[]⟩
  else ⟨54,true,[]⟩

def routed (c : Bytes) (s : Source) (plan : List Step) :=
  let n := s.names.length
  Entry.gate c s.selector n && Entry.prologue c n &&
  Entry.reply c && Region.reject c 23 &&
  check c (37+4*n) 23 n s.result plan

theorem runtime {c : Bytes} {s : Source} {plan : List Step}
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
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at cert
    obtain ⟨⟨⟨⟨width,_⟩,_⟩,_⟩,accept⟩ := cert
    let a := Entry.args s.names.length i
    have count : a.length = s.names.length := by simp [a,Entry.args]
    have path := begin.trans (Entry.enter enter width)
    have part := sound (i:=i) (m:=[]) (tail:=[]) body count (Entry.words _ _)
      (label.valid (Bool.and_eq_true_iff.mp reply).1) (by simp)
    change Returned _ _ _ _ _ _ _ _ _ (s.result.eval (Entry.args s.names.length i)) at part
    cases he : s.result.eval (Entry.args s.names.length i) with
    | none =>
      rw [he] at part
      obtain ⟨xs,room,rest⟩ := part
      exact Entry.failure deny room (path.trans rest) fuel
    | some x =>
      rw [he] at part
      have endPath := path.trans part.2
      have ⟨known,eq⟩ := initial a
      rw [count] at known eq
      have trace := reflects accept known
      rw [eq] at trace
      have he' : s.result.eval a = some x := he
      rw [he'] at trace
      have cost := paid (xs:=[x]) trace
      simp only [gas,finishGas,he',cost,Option.isSome_some,↓reduceIte] at endPath
      exact Entry.success reply endPath fuel
  next no =>
    rw [ite_eq_right no] at begin
    exact Entry.failure deny (by simp) begin fuel

def validates (raw : List Nat) (rt : Bytes) (tag frame : Nat) (plan : List Step) : Bool :=
  match DSL.Checked.parse raw with
  | .error _ => false
  | .ok s => routed rt s plan && decide (tag = s.selector ∧ frame = successFrame s.names.length plan)

open EVM.Deployment

structure Certified (raw : List Nat) (init rt : Bytes)
    (baseFee bootFee total tag frame : Nat) (plan : List Step) : Prop where
  creation : ∀ i fuel, EVM.run init i fuel = (Proof.boot rt bootFee i).settle fuel
  deployment : ∀ sender addr value fuel access,
    EVM.Deployment.run init sender addr value fuel access =
      if value = 0 then
        install fuel (baseFee + accessFee access) (total + accessFee access) rt (EVM.Deployment.initial addr access)
      else reject fuel (baseFee + accessFee access) (baseFee + 20 + accessFee access) []
  source : ∃ s, (DSL.Checked.parse raw).toOption = some s ∧ tag = s.selector ∧
    frame = successFrame s.names.length plan ∧
    ∀ i fuel, EVM.run rt i fuel = (bill s plan i).settle fuel

theorem certify {raw : List Nat} {init rt : Bytes}
    {baseFee bootFee total tag frame : Nat} {plan : List Step}
    (creation : ∀ i fuel, EVM.run init i fuel = (Proof.boot rt bootFee i).settle fuel)
    (prices : init.length ≤ 49152 ∧ validCode rt = true ∧ base init = baseFee ∧
      baseFee + bootFee + deposit rt = total)
    (ok : validates raw rt tag frame plan = true) :
    Certified raw init rt baseFee bootFee total tag frame plan := by
  have initOnly := Proof.Deployment.ofBoot (c:={name:="",methods:=[]})
    (Proof.initSpec (by decide +kernel) rfl rfl rfl) creation prices
  refine ⟨creation,initOnly.receipt,?_⟩
  unfold validates at ok
  cases parsed : DSL.Checked.parse raw with
  | error _ => simp [parsed] at ok
  | ok s =>
    simp only [parsed,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨s,rfl,ok.2.1,ok.2.2,runtime ok.1⟩

end FormalEVM.IR.Checked

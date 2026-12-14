import FormalEVM.Proof.Bundle.Calls
import FormalEVM.Proof.Steps
import FormalEVM.World.ExactPath

/-! A statically linked call site starts at its PUSH20. The proof does
    not assume the caller reaches that PC or that the callee succeeds. -/
namespace FormalEVM.Proof.Bundle
open World World.Execution

inductive Mode where
  | call | delegate | static
  deriving DecidableEq

def Mode.byte : Mode → UInt8
  | .call => 0xf1
  | .delegate => 0xf4
  | .static => 0xfa

structure Binds (ds : List Item) (src dst : Item) (pc : Nat) (how : Mode) : Prop where
  caller : src ∈ ds
  callee : dst ∈ ds
  push : src.image[pc]? = some 0x73
  address : EVM.read 20 (src.image.drop (pc+1)) = dst.target.val
  gas : src.image[pc+21]? = some 0x5a
  call : src.image[pc+22]? = some how.byte

/-- State immediately before the call-family opcode. -/
def prepared (p : Process) (target : Address) : Process :=
  next p 5 ⟨p.cpu.pc+22,(p.env.gas-5)::target.val::p.cpu.stack,p.cpu.memory⟩ p.journal

/-- No rule is consulted for stack faults, caller OOG or refused calls.
    A child returning none remains unsupported at the parent. -/
def dispatch (rule : Rule) (j : State) (p : Process) (target : Address) : Option Outcome :=
  if p.env.gas < 5 ∨ 1022 < p.cpu.stack.length then some ⟨j,.exception,0,p.observations⟩ else
  match Calls.beginCall (prepared p target) with
  | .unsupported => none
  | .exception => some ⟨j,.exception,0,p.observations⟩
  | .refused q => eval j q
  | .entered t => (rule t.entry t.child).bind fun a => eval j (resume t a)

variable {sender : Address} {nonce pc : Nat} {ds : List Item} {src dst : Item}
  {how : Mode} {p : Process} {rule : Rule} {t : Call}

private theorem targetOf {g : Nat} {rest : List Nat} {target : Address}
    {op : UInt8} {msg : Calls.Message}
    (h : Calls.parse op (g::target.val::rest) = .call msg) :
    msg.target = target := by
  unfold Calls.parse at h
  split at h <;> cases h
  all_goals
    rename_i _ eq
    simp only [List.cons.injEq] at eq
    rw [← eq.2.1]
    exact Fin.ext (Nat.mod_eq_of_lt target.isLt)

private theorem childOf {parent child : Frame} {kind : Kind} {target : Address} {args gas}
    (h : parent.child kind target args gas = some child) : child.codeAt = target := by
  cases kind <;> simp only [Frame.child] at h
  · split at h <;> cases h; rfl
  all_goals cases h; rfl

theorem destination {target : Address}
    (began : Calls.beginCall (prepared p target) = .entered t) : t.child.codeAt = target :=
  (childOf (Calls.entered began).dispatch).trans
    (targetOf (rest := p.cpu.stack) (Calls.entered began).opcode)

private theorem branch {p : Process} (op : (image p)[p.cpu.pc]? = some how.byte) :
    step p = match Calls.beginCall p with
      | .exception => .halt .exception 0
      | .refused q => .next q
      | .entered t => .enter t
      | .unsupported => .unsupported := by
  rw [step,EVM.Storage.step,EVM.step]
  dsimp only
  rw [op]
  cases how <;> change extra p = _
  all_goals rw [extra]; dsimp only; rw [op]; rfl

private theorem two {a : Address}
    (push : (image p)[p.cpu.pc]? = some 0x73)
    (addr : EVM.read 20 ((image p).drop (p.cpu.pc+1)) = a.val)
    (gas : (image p)[p.cpu.pc+21]? = some 0x5a) (j : State) :
    eval j p = if p.env.gas < 5 ∨ 1022 < p.cpu.stack.length then
      some ⟨j,.exception,0,p.observations⟩ else eval j (prepared p a) := by
  let b : EVM.Frame := ⟨p.cpu.pc+21,a.val::p.cpu.stack,p.cpu.memory⟩
  let q := next p 3 b p.journal
  have first : step p = Execution.advance p 3 0 b p.journal :=
    step_pure (Steps.push20 (by rw [push]; rfl) addr)
  have second : step q = Execution.advance q 2 0
      ⟨q.cpu.pc+1,(q.env.gas-2)::q.cpu.stack,q.cpu.memory⟩ q.journal := by
    apply step_gas
    change ((image p)[p.cpu.pc+21]?.getD 0).toNat = _
    rw [gas]; rfl
  have size : b.stack.length = p.cpu.stack.length + 1 := rfl
  by_cases early : p.env.gas < 3 ∨ b.stack.length > 1024
  · rw [Execution.advance,ite_eq_left (by omega)] at first
    rw [ite_eq_left (by omega)]
    exact Execution.halt first _
  rw [eval_advance first (by decide) (by omega) (Nat.zero_le _) (by omega)]
  have left : q.env.gas = p.env.gas - 3 := rfl
  have len : q.cpu.stack.length = b.stack.length := rfl
  split
  · rw [Execution.advance,ite_eq_left (by simp only [List.length_cons]; omega)] at second
    exact Execution.halt second _
  · rw [eval_advance second (by decide) (by omega) (Nat.zero_le _)
      (by simp only [List.length_cons]; omega)]
    simp only [q,b,next,prepared,Nat.sub_sub]

theorem Binds.execute (site : Binds ds src dst pc how)
    (valid : Valid sender nonce ds) (cert : Implements dst rule)
    (h : Installed ds p.journal) (atSrc : p.env.codeAt = src.target)
    (start : p.cpu.pc = pc) (j : State) :
    eval j p = dispatch rule j p dst.target := by
  have img : image p = src.image := by unfold image; rw [atSrc,h src site.caller]
  rw [two (a := dst.target) (by rw [img,start,site.push])
    (by rw [img,start,site.address]) (by rw [img,start,site.gas]),dispatch]
  split
  · rfl
  let q := prepared p dst.target
  have op : (image q)[q.cpu.pc]? = some how.byte := by
    change (image p)[p.cpu.pc+22]? = _
    rw [img,start,site.call]
  have action := branch op
  cases go : Calls.beginCall (prepared p dst.target) with
  | entered t => exact valid.invoke (p := q) h site.callee cert go (destination go) j
  | exception =>
    rw [show Calls.beginCall q = _ from go] at action
    exact Execution.halt action _
  | refused r =>
    rw [show Calls.beginCall q = _ from go] at action
    exact eval_next action _
  | unsupported =>
    rw [show Calls.beginCall q = _ from go] at action
    change eval j q = none
    rw [eval,drive,action]

end FormalEVM.Proof.Bundle

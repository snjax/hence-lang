import FormalEVM.World.Gate

/-! Write transient key zero around an interaction window.
    Reverts restore the caller's entry journal, including the old lock. -/
namespace FormalEVM.World.Execution.Gate
open Calls
set_option maxRecDepth 8000
set_option maxHeartbeats 450000

/-- PUSH1 1 PUSH0 TSTORE. -/
structure Acquire (code : Bytes) (pc : Nat) : Prop where
  value : (code[pc]?.getD 0).toNat = 0x60
  one : EVM.read 1 (code.drop (pc+1)) = 1
  key : (code[pc+2]?.getD 0).toNat = 0x5f
  store : (code[pc+3]?.getD 0).toNat = 0x5d

/-- PUSH0 PUSH0 TSTORE. -/
structure Release (code : Bytes) (pc : Nat) : Prop where
  value : (code[pc]?.getD 0).toNat = 0x5f
  key : (code[pc+1]?.getD 0).toNat = 0x5f
  store : (code[pc+2]?.getD 0).toNat = 0x5d

def write (p : Process) (gas pc value : Nat) : Process :=
  next p gas {p.cpu with pc} (writeTransient p.journal p.env.owner 0 value)

def acquire (p : Process) := write p 105 (p.cpu.pc + 4) 1
def release (p : Process) := write p 104 (p.cpu.pc + 3) 0

variable {p : Process} {pc gas value : Nat} {owner : Address} {j : State}

private theorem write_path
    (path : EVM.Path (image p) (Pure.input p.env) p.cpu gas
      ⟨pc,0::value::p.cpu.stack,p.cpu.memory⟩)
    (store : ((image p)[pc]?.getD 0).toNat = 0x5d)
    (width : p.cpu.stack.length ≤ 1022) (rw : p.env.readOnly = false) :
    Linear p (gas+100) (write p (gas+100) (pc+1) value) := by
  let q := next p gas ⟨pc,0::value::p.cpu.stack,p.cpu.memory⟩ p.journal
  have op := step_tstore (p := q) (k := 0) (v := value) (stack := p.cpu.stack) store rfl rw
  have done := (Linear.pure path).trans (Linear.step op (by decide) (by simp; omega))
  simpa only [q,write,next,Nat.sub_sub] using done

private theorem static_write
    (path : EVM.Path (image p) (Pure.input p.env) p.cpu gas
      ⟨pc,0::value::p.cpu.stack,p.cpu.memory⟩)
    (store : ((image p)[pc]?.getD 0).toNat = 0x5d)
    (ro : p.env.readOnly = true) (entry : State) :
    eval entry p = some ⟨entry,.exception,0,p.observations⟩ := by
  let q := next p gas ⟨pc,0::value::p.cpu.stack,p.cpu.memory⟩ p.journal
  by_cases low : p.env.gas < gas
  · exact (Linear.pure path).low low entry
  rw [(Linear.pure path).paid (Nat.le_of_not_gt low) entry]
  exact halt (step_tstore_static (p := q) (k := 0) (v := value) (stack := p.cpu.stack)
    store rfl ro) entry

private theorem Acquire.path (h : Acquire (image p) p.cpu.pc)
    (width : p.cpu.stack.length ≤ 1022) :
    EVM.Path (image p) (Pure.input p.env) p.cpu 5
      ⟨p.cpu.pc+3,0::1::p.cpu.stack,p.cpu.memory⟩ := by
  apply EVM.Path.first (g := 3) (b := ⟨p.cpu.pc+2,1::p.cpu.stack,p.cpu.memory⟩)
    (Proof.Steps.push1 h.value h.one) (by simp; omega)
  apply EVM.Path.first (g := 2) (b := ⟨p.cpu.pc+3,0::1::p.cpu.stack,p.cpu.memory⟩)
    (pushZero h.key) (by simp; omega)
  exact .refl _

private theorem Release.path (h : Release (image p) p.cpu.pc)
    (width : p.cpu.stack.length ≤ 1022) :
    EVM.Path (image p) (Pure.input p.env) p.cpu 4
      ⟨p.cpu.pc+2,0::0::p.cpu.stack,p.cpu.memory⟩ := by
  apply EVM.Path.first (g := 2) (b := ⟨p.cpu.pc+1,0::p.cpu.stack,p.cpu.memory⟩)
    (pushZero h.value) (by simp; omega)
  apply EVM.Path.first (g := 2) (b := ⟨p.cpu.pc+2,0::0::p.cpu.stack,p.cpu.memory⟩)
    (pushZero h.key) (by simp; omega)
  exact .refl _

theorem Acquire.path_rw (h : Acquire (image p) p.cpu.pc)
    (width : p.cpu.stack.length ≤ 1022) (rw : p.env.readOnly = false) :
    Linear p 105 (acquire p) := write_path (h.path width) h.store width rw

theorem Acquire.static (h : Acquire (image p) p.cpu.pc)
    (width : p.cpu.stack.length ≤ 1022) (ro : p.env.readOnly = true) (entry : State) :
    eval entry p = some ⟨entry,.exception,0,p.observations⟩ :=
  static_write (h.path width) h.store ro entry

theorem Release.path_rw (h : Release (image p) p.cpu.pc)
    (width : p.cpu.stack.length ≤ 1022) (rw : p.env.readOnly = false) :
    Linear p 104 (release p) := write_path (h.path width) h.store width rw

theorem Release.static (h : Release (image p) p.cpu.pc)
    (width : p.cpu.stack.length ≤ 1022) (ro : p.env.readOnly = true) (entry : State) :
    eval entry p = some ⟨entry,.exception,0,p.observations⟩ :=
  static_write (h.path width) h.store ro entry

theorem acquired (p : Process) : locked (acquire p).journal p.env.owner := by
  simp [locked, acquire, write, next, writeTransient]

theorem released (p : Process) :
    (release p).journal.ledger.state.transient p.env.owner 0 = 0 := by
  simp [release, write, next, writeTransient]

theorem restored (free : j.ledger.state.transient owner 0 = 0) :
    writeTransient (writeTransient j owner 0 1) owner 0 0 = j := by
  have same : (fun a k => if a = owner ∧ k = 0 then 0 else
      if a = owner ∧ k = 0 then 1 else j.ledger.state.transient a k) =
      j.ledger.state.transient := by
    funext a k
    split
    · next h => rw [h.1,h.2,free]
    · rfl
  simp only [writeTransient,same]

end FormalEVM.World.Execution.Gate

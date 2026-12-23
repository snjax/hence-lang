import Hence.World.ExactPath
import Hence.World.Straight
import Hence.Proof.Steps

/-! Owner-local gate for all selectors, including unknown selectors,
    fallback and view. The gate observes no calldata or call value. -/
namespace Hence.World.Execution.Gate
open Calls
set_option maxRecDepth 8000
set_option maxHeartbeats 450000

variable [H : EVM.Hash]

/-- PUSH0 TLOAD PUSH1 reject JUMPI, with a checked JUMPDEST. -/
structure Check (code : Bytes) (pc reject : Nat) : Prop where
  zero : (code[pc]?.getD 0).toNat = 0x5f
  load : (code[pc+1]?.getD 0).toNat = 0x5c
  dest : (code[pc+2]?.getD 0).toNat = 0x60
  arg : EVM.read 1 (code.drop (pc+3)) = reject
  branch : (code[pc+4]?.getD 0).toNat = 0x57
  valid : reject ∈ EVM.jumpdests code

/-- JUMPDEST PUSH0 PUSH0 REVERT. May be shared with dispatch failures. -/
structure Deny (code : Bytes) (reject : Nat) : Prop where
  label : (code[reject]?.getD 0).toNat = 0x5b
  offset : (code[reject+1]?.getD 0).toNat = 0x5f
  size : (code[reject+2]?.getD 0).toNat = 0x5f
  revert : (code[reject+3]?.getD 0).toNat = 0xfd

structure Installed (code : Bytes) (reject : Nat) : Prop where
  gate : Check code 0 reject
  deny : Deny code reject

/-- Preserve exact eval even if the remaining program is unsupported. -/
structure Linear (p : Process) (cost : Nat) (q : Process) : Prop where
  paid : cost ≤ p.env.gas → ∀ j, eval j p = eval j q
  low : p.env.gas < cost → ∀ j, eval j p = some ⟨j,.exception,0,p.observations⟩
  gas : q.env.gas = p.env.gas - cost
  seen : q.observations = p.observations

variable {p q t : Process} {cost more : Nat} {cpu : EVM.Frame} {j : State}

theorem Linear.straight (path : Linear p cost q) : Straight p cost q :=
  ⟨fun enough e _ tail => (path.paid enough e).trans tail,path.low,path.gas,path.seen⟩

theorem Linear.trans (a : Linear p cost q) (b : Linear q more t) :
    Linear p (cost+more) t := by
  have h := a.straight.trans b.straight
  refine ⟨?_,h.low,h.gas,h.seen⟩
  intro enough entry
  have gas := a.gas
  exact (a.paid (by omega) entry).trans (b.paid (by omega) entry)

theorem Linear.pure (path : EVM.Path (image p) (Pure.input p.env) p.cpu cost cpu) :
    Linear p cost (next p cost cpu p.journal) :=
  ⟨eval_pure path,pure_short path,rfl,rfl⟩

theorem Linear.step (h : Execution.step p = advance p cost 0 cpu j) (pos : 0 < cost)
    (width : cpu.stack.length ≤ 1024) : Linear p cost (next p cost cpu j) :=
  ⟨fun paid => eval_advance h pos paid (Nat.zero_le _) width,short h,rfl,rfl⟩

def locked (j : State) (owner : Address) := j.ledger.state.transient owner 0 ≠ 0

def moved (p : Process) (gas pc : Nat) : Process :=
  next p gas {p.cpu with pc} p.journal

def opened (p : Process) : Process := moved p 115 (p.cpu.pc + 5)

def refusal (j : State) (gas : Nat) (obs : List Observation := []) : Outcome :=
  if gas < 120 then ⟨j,.exception,0,obs⟩ else ⟨j,.reverted [],gas-120,obs⟩

variable {code : Bytes} {d pc : Nat} {f : Frame}

omit H in
theorem pushZero {i : EVM.Input} {s : List Nat} {m : Bytes}
    (op : (code[pc]?.getD 0).toNat = 0x5f) :
    EVM.step code i ⟨pc,s,m⟩ = .next 2 ⟨pc+1,0::s,m⟩ := by
  simp only [EVM.step,op]

private theorem Check.route (h : Check (image p) p.cpu.pc d)
    (width : p.cpu.stack.length ≤ 1022) :
    Linear p 115 (moved p 115
      (if p.journal.ledger.state.transient p.env.owner 0 = 0 then p.cpu.pc+5 else d)) := by
  let a := next p 2 ⟨p.cpu.pc+1,0::p.cpu.stack,p.cpu.memory⟩ p.journal
  let x := p.journal.ledger.state.transient p.env.owner 0
  let b := next a 100 ⟨p.cpu.pc+2,x::p.cpu.stack,p.cpu.memory⟩ a.journal
  have pa : Linear p 2 a :=
    Linear.step (step_pure (p := p) (b := ⟨p.cpu.pc+1,0::p.cpu.stack,p.cpu.memory⟩)
      (pushZero h.zero)) (by decide) (by simp; omega)
  have ab : Linear a 100 b :=
    Linear.step (step_tload (p := a) (k := 0) (stack := p.cpu.stack) h.load rfl)
      (by decide) (by simp; omega)
  have path : EVM.Path (image b) (Pure.input b.env) b.cpu 13
      ⟨if x = 0 then p.cpu.pc+5 else d,p.cpu.stack,p.cpu.memory⟩ := by
    apply EVM.Path.first (g := 3) (b := ⟨p.cpu.pc+4,d::x::p.cpu.stack,p.cpu.memory⟩)
      (Proof.Steps.push1 h.dest h.arg) (by simp;omega)
    apply EVM.Path.first (g := 10)
      (b := ⟨if x = 0 then p.cpu.pc+5 else d,p.cpu.stack,p.cpu.memory⟩)
      (Proof.Steps.conditional h.branch h.valid) (by simp;omega)
    exact .refl _
  simpa only [a,b,x,moved,next,Nat.sub_sub] using (pa.trans ab).trans (Linear.pure path)

theorem Check.opened (h : Check (image p) p.cpu.pc d)
    (width : p.cpu.stack.length ≤ 1022) (free : p.journal.ledger.state.transient p.env.owner 0 = 0) :
    Linear p 115 (Gate.opened p) := by
  have ok := h.route width
  rw [ite_eq_left free] at ok
  exact ok

omit H in
theorem Deny.path (h : Deny code d) (i : EVM.Input) (s : List Nat) (m : Bytes)
    (width : s.length ≤ 1022) :
    EVM.Path code i ⟨d,s,m⟩ 5 ⟨d+3,0::0::s,m⟩ := by
  apply EVM.Path.first (g := 1) (b := ⟨d+1,s,m⟩)
    (by simp only [EVM.step,h.label]) (by simp;omega)
  apply EVM.Path.first (g := 2) (b := ⟨d+2,0::s,m⟩) (pushZero h.offset) (by simp;omega)
  apply EVM.Path.first (g := 2) (b := ⟨d+3,0::0::s,m⟩) (pushZero h.size) (by simp;omega)
  exact .refl _

theorem Check.refused (h : Check (image p) p.cpu.pc d) (deny : Deny (image p) d)
    (width : p.cpu.stack.length ≤ 1022) (busy : locked p.journal p.env.owner) (entry : State) :
    eval entry p = some (refusal entry p.env.gas p.observations) := by
  have jump := h.route width
  rw [ite_eq_right busy] at jump
  let q := moved p 115 d
  have path : EVM.Path (image q) (Pure.input q.env) q.cpu 5
      ⟨d+3,0::0::p.cpu.stack,p.cpu.memory⟩ := deny.path _ _ _ width
  have trace := jump.trans (Linear.pure path)
  rw [refusal]
  split
  · exact trace.low (by assumption) entry
  next enough =>
    rw [trace.paid (Nat.le_of_not_gt enough) entry]
    let last := next q 5 ⟨d+3,0::0::p.cpu.stack,p.cpu.memory⟩ q.journal
    have lastStep : EVM.step (image last) (Pure.input last.env) last.cpu = .halt 0 true [] := by
      change EVM.step (image p) _ ⟨d+3,0::0::p.cpu.stack,p.cpu.memory⟩ = _
      simp [EVM.step,deny.revert,EVM.expand,EVM.slice]
    have final := halt (halt_pure (p := last) lastStep (Nat.zero_le _)) entry
    simpa only [last,q,moved,next,close,Exit.success,Nat.sub_zero,Nat.sub_sub,
      Bool.false_eq_true,↓reduceIte] using final

theorem Installed.run_locked (h : Installed (j.ledger.code f.codeAt) d)
    (native : precompile f.codeAt = false) (busy : locked j f.owner) :
    run j f = some (refusal j f.gas) := by
  rw [run,native]
  exact Check.refused (p := start j f) h.gate h.deny (by change (0:Nat) ≤ 1022; decide) busy j

theorem Installed.run_open (h : Installed (j.ledger.code f.codeAt) d)
    (native : precompile f.codeAt = false) (free : j.ledger.state.transient f.owner 0 = 0) :
    run j f = if f.gas < 115 then some ⟨j,.exception,0,[]⟩ else eval j (opened (start j f)) := by
  have path := Check.opened (p := start j f) h.gate (by change (0:Nat) ≤ 1022; decide) free
  rw [run,native]
  split
  · contradiction
  split
  · exact path.low (by assumption) j
  · exact path.paid (Nat.le_of_not_gt (by assumption)) j

end Hence.World.Execution.Gate

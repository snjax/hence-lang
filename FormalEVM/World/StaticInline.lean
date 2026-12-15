import FormalEVM.World.StaticExact

/-! Shared and inlined continuations of a strict, one-word STATICCALL.
Only the shared helper needs a return address and reloads the word itself. -/
namespace FormalEVM.World.Execution.StaticRead
open Calls IR
set_option maxHeartbeats 800000

inductive Resume
  | jump (dest : Nat)
  | direct (dest : Nat)

namespace Resume
def pc : Resume → Nat | .jump n | .direct n => n
def rest : Resume → List Nat → List Nat | .jump n, xs => n::xs | .direct _, xs => xs
def stack : Resume → Nat → List Nat → List Nat
  | .jump _, w, xs => w::xs
  | .direct _, _, xs => xs
def cost : Resume → Nat | .jump _ => 53 | .direct _ => 27
def failed : Resume → Nat | .jump _ => 21 | .direct _ => 32
def malformed : Resume → Nat | .jump _ => 42 | .direct _ => 32

def check (r : Resume) (c : Bytes) (labels : List Nat) (start d : Nat) :=
  match r with
  | .jump n => exactGuard c labels start d n
  | .direct n =>
    Region.sees c (start+2) [.op 61,.lit 1 32,.op 20,.op 22,.op 21,.lit 1 d,.op 87] &&
    decide (d ∈ labels) && Region.sees c d [.op 91,.op 95,.op 95,.op 253] &&
    decide (n = start+11)

def back (r : Resume) (q : Process) (word : Nat) (xs : List Nat) :=
  next q r.cost ⟨r.pc,r.stack word xs,q.cpu.memory⟩ q.journal

def strict (r : Resume) (j : State) (q : Process) (xs : List Nat) (ex : Exit) :=
  if ex.success then
    if (data ex).length = 32 then
      if q.env.gas < r.cost then some ⟨j,.exception,0,q.observations⟩
      else eval j (r.back q (EVM.read 32 (data ex)) xs)
    else Gate.rejected j q r.malformed
  else Gate.rejected j q r.failed
end Resume

variable {p q : Process} {pc d ret : Nat} {xs : List Nat}
  {target : Address} {args : Bytes} {off : Nat}

private theorem inlineGuard (start : q.cpu.pc = pc) (b : Bool)
    (stack : q.cpu.stack = (if b then 1 else 0)::xs)
    (ok : Region.sees (image q) pc [.op 61,.lit 1 32,.op 20,.op 22,.op 21,.lit 1 d,.op 87] = true)
    (valid : d ∈ EVM.jumpdests (image q)) (width : xs.length ≤ 1018) :
    Gate.Linear q 27 (next q 27 ⟨if b = true ∧ q.returnData.length = 32 then pc+9 else d,xs,q.cpu.memory⟩ q.journal) := by
  simp only [Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
  obtain ⟨size,⟨push,value⟩,eq,andOp,zero,⟨pushD,toD⟩,jump⟩ := ok
  let n := q.returnData.length
  let status := if b then 1 else 0
  let a := next q 2 ⟨pc+1,n::status::xs,q.cpu.memory⟩ q.journal
  have read : Gate.Linear q 2 a := by
    have step := step_returndatasize (p:=q) (by rw [opcode,start];exact size)
    rw [start,stack] at step
    exact Gate.Linear.step step (by decide) (by simp;omega)
  have tail : EVM.Path (image q) (Pure.input q.env) ⟨pc+1,n::status::xs,q.cpu.memory⟩ 25
      ⟨if b = true ∧ n = 32 then pc+9 else d,xs,q.cpu.memory⟩ := by
    refine EVM.Path.first (Proof.Steps.push1 push value) (by simp;omega) ?_
    refine EVM.Path.first (g:=3) (b:=⟨pc+4,EVM.flag (32=n)::status::xs,q.cpu.memory⟩) ?_ (by simp;omega) ?_
    · simp only [EVM.step,eq]
    refine EVM.Path.first (g:=3) (b:=⟨pc+5,(EVM.flag (32=n) &&& status)::xs,q.cpu.memory⟩) ?_ (by simp;omega) ?_
    · simp only [EVM.step,andOp]
    refine EVM.Path.first (g:=3) (b:=⟨pc+6,EVM.flag ((EVM.flag (32=n) &&& status)=0)::xs,q.cpu.memory⟩)
      ?_ (by simp;omega) ?_
    · simp only [EVM.step,zero]
    refine EVM.Path.first (Proof.Steps.push1 pushD toD) (by simp;omega) ?_
    have iff : (EVM.flag ((EVM.flag (32=n) &&& status)=0)=0) ↔ b = true ∧ n = 32 := by
      cases b <;> by_cases h : 32 = n <;> simp [EVM.flag,status,h,eq_comm (a:=n)]
    simp only [←iff]
    exact EVM.Path.first (Proof.Steps.conditional jump valid) (by simp;omega) (.refl _)
  simpa only [a,n,status,next,Nat.sub_sub] using read.trans (Gate.Linear.pure (p:=a) tail)

private theorem directAfter
    (ok : (Resume.direct ret).check (image q) (EVM.jumpdests (image q)) pc d = true)
    (start : q.cpu.pc = pc+2) (ex : Exit)
    (stack : q.cpu.stack = (if ex.success then 1 else 0)::xs)
    (raw : q.returnData = data ex) (width : xs.length ≤ 1018) (j : State) :
    eval j q = (Resume.direct ret).strict j q xs ex := by
  simp only [Resume.check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨guard,valid⟩,deny⟩,rfl⟩ := ok
  have reject : Gate.Deny (image q) d := by
    simp only [Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at deny
    exact ⟨deny.1,deny.2.1,deny.2.2.1,deny.2.2.2⟩
  have path := inlineGuard start ex.success stack guard valid width
  rw [raw] at path
  unfold Resume.strict
  by_cases h : ex.success = true ∧ (data ex).length = 32
  · rw [ite_eq_left h] at path
    rw [ite_eq_left h.1,ite_eq_left h.2]
    split
    · exact path.low (by assumption) j
    next paid => exact path.paid (Nat.le_of_not_lt paid) j
  · rw [ite_eq_right h] at path
    have fail := reject.linear (q:=next q 27 ⟨d,xs,q.cpu.memory⟩ q.journal) path rfl (by omega) j
    split
    · rw [ite_eq_right (fun size => h ⟨by assumption,size⟩)]
      exact fail
    · exact fail

theorem Site.resume (r : Resume) (h : Site p target args (r.rest xs) off)
    (ok : r.check (image p) (EVM.jumpdests (image p)) p.cpu.pc d = true) (j : State) :
    eval j p =
      if p.env.gas < fee p target then some ⟨j,.exception,0,p.observations⟩
      else if p.journal.depth+1 > 1024 then Gate.rejected j (declined p target (r.rest xs)) r.failed
      else (run (entry p target) (child p target args)).bind
        (fun a => r.strict j (finish p target args (r.rest xs) a) xs a.exit) := by
  cases r with
  | jump ret => exact Site.strictWord (ret:=ret) (xs:=xs) (d:=d) h ok j
  | direct ret =>
    rw [h.execute]
    split
    · rfl
    split
    · exact directAfter (q:=declined p target xs) ok rfl .refused rfl rfl h.width j
    cases ran : run (entry p target) (child p target args) with
    | none => rfl
    | some a =>
      have same := image_eq ran xs
      rw [←same] at ok
      exact directAfter (q:=finish p target args xs a) ok rfl a.exit rfl rfl h.width j

end FormalEVM.World.Execution.StaticRead

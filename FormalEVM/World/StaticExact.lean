import FormalEVM.Proof.Arithmetic
import FormalEVM.World.StaticRead
import FormalEVM.World.GateTree
import FormalEVM.World.Reject
import FormalEVM.IR.Region

/-! A strict single-word STATICCALL continuation. A revert and a successful
    return of length other than 32 use different rejection paths. -/
namespace FormalEVM.World.Execution.StaticRead
open Calls IR
set_option maxRecDepth 10000
set_option maxHeartbeats 800000

def exactGuard (c : Bytes) (labels : List Nat) (pc d ret : Nat) :=
  Region.sees c (pc+2) [.op 21,.lit 1 d,.op 87] &&
  Region.sees c (pc+6) [.op 61,.lit 1 32,.op 24,.lit 1 d,.op 87] &&
  Region.sees c (pc+13) [.op 95,.op 81,.op 144,.op 86] &&
  decide (d ∈ labels) && decide (ret ∈ labels) &&
  Region.sees c d [.op 91,.op 95,.op 95,.op 253]

variable {q p : Process} {c : Bytes} {pc d ret : Nat} {xs : List Nat}
  {target : Address} {args : Bytes} {a : Outcome} {off : Nat}

theorem guardStatus {s : List Nat} (i : EVM.Input) (m : Bytes)
    (ok : Region.sees c (pc) [.op 21,.lit 1 d,.op 87] = true)
    (valid : d ∈ EVM.jumpdests c) (width : s.length ≤ 1022) (b : Bool) :
    EVM.Path c i ⟨pc,(if b then 1 else 0)::s,m⟩ 16 ⟨if b then pc+4 else d,s,m⟩ := by
  simp only [Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
  obtain ⟨zero,⟨push,toD⟩,jump⟩ := ok
  refine EVM.Path.first (g:=3) (b:=⟨pc+1,EVM.flag ((if b then 1 else 0) = 0)::s,m⟩) ?_
    (by simp;omega) ?_
  · simp only [EVM.step,zero]
  refine EVM.Path.first (Proof.Steps.push1 push toD) (by simp;omega) ?_
  have cond := Proof.Steps.conditional (i:=i) (s:=s) (mem:=m)
    (x:=EVM.flag ((if b then 1 else 0) = 0)) jump valid
  cases b <;> exact EVM.Path.first cond (by simp;omega) (.refl _)

theorem guardSize {s : List Nat} (start : q.cpu.pc = pc) (stack : q.cpu.stack = s)
    (ok : Region.sees (image q) (pc) [.op 61,.lit 1 32,.op 24,.lit 1 d,.op 87] = true)
    (valid : d ∈ EVM.jumpdests (image q)) (width : s.length ≤ 1022) :
    Gate.Linear q 21 (next q 21 ⟨if q.returnData.length = 32 then pc+7 else d,s,q.cpu.memory⟩ q.journal) := by
  simp only [Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
  obtain ⟨size,⟨push,value⟩,xor,⟨pushD,toD⟩,jump⟩ := ok
  let n := q.returnData.length
  let a := next q 2 ⟨pc+1,n::s,q.cpu.memory⟩ q.journal
  have read : Gate.Linear q 2 a := by
    have step := step_returndatasize (p:=q) (by rw [opcode,start];exact size)
    rw [start,stack] at step
    exact Gate.Linear.step step (by decide) (by simp;omega)
  have tail : EVM.Path (image q) (Pure.input q.env) ⟨pc+1,n::s,q.cpu.memory⟩ 19
      ⟨if n = 32 then pc+7 else d,s,q.cpu.memory⟩ := by
    refine EVM.Path.first (Proof.Steps.push1 push value) (by simp;omega) ?_
    refine EVM.Path.first (g:=3) (b:=⟨pc+4,(32 ^^^ n)::s,q.cpu.memory⟩) ?_ (by simp;omega) ?_
    · simp only [EVM.step,xor]
    refine EVM.Path.first (Proof.Steps.push1 pushD toD) (by simp;omega) ?_
    have eq : (32 ^^^ n = 0) ↔ n = 32 := by rw [Proof.xor_zero,eq_comm]
    simp only [←eq]
    exact EVM.Path.first (Proof.Steps.conditional jump valid) (by simp;omega) (.refl _)
  simpa only [a,n,next,Nat.sub_sub] using read.trans (Gate.Linear.pure (p:=a) tail)

private theorem last (i : EVM.Input) (m : Bytes) (room : 32 ≤ m.length)
    (ok : Region.sees c (pc+13) [.op 95,.op 81,.op 144,.op 86] = true)
    (valid : ret ∈ EVM.jumpdests c) (width : xs.length ≤ 1021) :
    EVM.Path c i ⟨pc+13,ret::xs,m⟩ 16 ⟨ret,EVM.read 32 m::xs,m⟩ := by
  simp only [Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
  obtain ⟨zero,load,swap,jump⟩ := ok
  have len : (m.take 32).length = 32 := by rw [List.length_take,Nat.min_eq_left room]
  have ident : EVM.put m 0 (EVM.slice m 0 32) = m := by
    have nonempty : (m.take 32).isEmpty = false :=
      List.isEmpty_eq_false_iff.mpr (fun bad => by rw [bad] at len; contradiction)
    simp [EVM.put,EVM.slice,len,nonempty]
  have price : EVM.expand m 0 32 = 0 := by
    simp [EVM.expand,EVM.memCost,EVM.words]
    omega
  refine EVM.Path.first (g:=2) (b:=⟨pc+14,0::ret::xs,m⟩) ?_ (by simp;omega) ?_
  · simp only [EVM.step,zero]
  refine EVM.Path.first (g:=3) (b:=⟨pc+15,EVM.read 32 m::ret::xs,m⟩) ?_ (by simp;omega) ?_
  · simp only [EVM.step,load,price,ident,List.drop_zero]
  refine EVM.Path.first (g:=3) (b:=⟨pc+16,ret::EVM.read 32 m::xs,m⟩) ?_ (by simp;omega) ?_
  · simp only [EVM.step,swap];rfl
  refine EVM.Path.first (g:=8) (b:=⟨ret,EVM.read 32 m::xs,m⟩) ?_ (by simp;omega) (.refl _)
  simp only [EVM.step,jump,ite_eq_left valid]

/-- Successful continuation including JUMP, before the return JUMPDEST. -/
def back (q : Process) (ret word : Nat) (xs : List Nat) :=
  next q 53 ⟨ret,word::xs,q.cpu.memory⟩ q.journal

def strict (j : State) (q : Process) (ret : Nat) (xs : List Nat) (ex : Exit) :=
  if ex.success then
    if (data ex).length = 32 then
      if q.env.gas < 53 then some ⟨j,.exception,0,q.observations⟩
      else eval j (back q ret (EVM.read 32 (data ex)) xs)
    else Gate.rejected j q 42
  else Gate.rejected j q 21

theorem exactAfter (ok : exactGuard (image q) (EVM.jumpdests (image q)) pc d ret = true)
    (start : q.cpu.pc = pc+2) (ex : Exit)
    (stack : q.cpu.stack = (if ex.success then 1 else 0)::ret::xs)
    (raw : q.returnData = data ex) (room : 32 ≤ q.cpu.memory.length)
    (word : 32 ≤ (data ex).length → EVM.read 32 q.cpu.memory = EVM.read 32 (data ex))
    (width : xs.length ≤ 1021) (j : State) : eval j q = strict j q ret xs ex := by
  simp only [exactGuard,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,valid⟩,resumeAt⟩,deny⟩ := ok
  have reject : Gate.Deny (image q) d := by
    simp only [Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at deny
    exact ⟨deny.1,deny.2.1,deny.2.2.1,deny.2.2.2⟩
  have path := guardStatus (pc:=pc+2) (s:=ret::xs) (Pure.input q.env) q.cpu.memory h1 valid (by simp;omega) ex.success
  conv at path => arg 3; rw [←start,←stack]
  change EVM.Path _ _ q.cpu _ _ at path
  unfold strict
  split
  next yes =>
    rw [ite_eq_left yes] at path
    let b := next q 16 ⟨pc+6,ret::xs,q.cpu.memory⟩ q.journal
    have route := guardSize (pc:=pc+6) (q:=b) (s:=ret::xs) rfl rfl h2 valid (by simp;omega)
    rw [show b.returnData = data ex from raw] at route
    split
    next full =>
      rw [ite_eq_left full] at route
      have tail := last (Pure.input q.env) q.cpu.memory room h3 resumeAt width
      rw [word (by omega)] at tail
      let e := next b 21 ⟨pc+13,ret::xs,q.cpu.memory⟩ b.journal
      have all := ((Gate.Linear.pure path).trans route).trans (Gate.Linear.pure (p:=e) tail)
      split
      · exact all.low (by assumption) j
      next paid =>
        simpa only [next,b,e,back,Nat.sub_sub] using all.paid (Nat.le_of_not_lt paid) j
    next malformed =>
      rw [ite_eq_right malformed] at route
      exact reject.linear (q:=next b 21 ⟨d,ret::xs,q.cpu.memory⟩ b.journal)
        ((Gate.Linear.pure path).trans route) rfl (by simp;omega) j
  next failed =>
    rw [ite_eq_right failed] at path
    exact reject.eval path (by simp;omega) j

theorem Site.strictWord (h : Site p target args (ret::xs) off)
    (ok : exactGuard (image p) (EVM.jumpdests (image p)) p.cpu.pc d ret = true) (j : State) :
    eval j p =
      if p.env.gas < fee p target then some ⟨j,.exception,0,p.observations⟩
      else if p.journal.depth+1 > 1024 then Gate.rejected j (declined p target (ret::xs)) 21
      else (run (entry p target) (child p target args)).bind
        (fun a => strict j (finish p target args (ret::xs) a) ret xs a.exit) := by
  have room : 32 ≤ (buffer p).length := by rw [buffer_length]; exact Nat.le_trans h.room (padded p)
  have width : xs.length ≤ 1021 := by have := h.width; simp at this; omega
  rw [h.execute]
  split
  · rfl
  split
  · exact exactAfter (q:=declined p target (ret::xs)) ok rfl .refused rfl rfl room
      (by intro len; contradiction) width j
  cases ran : run (entry p target) (child p target args) with
  | none => rfl
  | some a =>
    have same := image_eq ran (ret::xs)
    rw [←same] at ok
    exact exactAfter ok rfl a.exit rfl rfl
      (show 32 ≤ (memory p a.exit).length by rw [memory_length h.room,←buffer_length]; exact room)
      (copied p a.exit) width j

/-- Every attempted reentry is blocked, including static reads and nested
    calls in reverted subtrees. The target itself may be the locked owner. -/
theorem blocked (gate : Gate.Installed (p.journal.ledger.code p.env.owner) d)
    (held : Gate.locked p.journal p.env.owner)
    (ran : run (entry p target) (child p target args) = some a) :
    ∀ o ∈ (⟨.staticCall,child p target args,a.exit,a.gasLeft⟩ :: a.observed),
      Gate.Blocked p.env.owner o :=
  (Gate.covered (j:=entry p target) (f:=child p target args) (pool:=p.env.owner) gate held (fun h => h) ran).observations _

end FormalEVM.World.Execution.StaticRead

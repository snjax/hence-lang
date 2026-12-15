import FormalEVM.World.AbiCall
import FormalEVM.World.StaticExact
import FormalEVM.IR.Dispatch

/-! Reusable continuation paths for ABI calls. Neither the old storage nor an
    ABI-conforming child is assumed. The callee may have returned arbitrary bytes. -/
namespace FormalEVM.World.Execution.AbiCall
open Calls IR
set_option maxRecDepth 9000
set_option maxHeartbeats 500000

variable {p q : Process} {pc d ret n a k : Nat} {s xs : List Nat} {yes : Bool}

def skip (p : Process) (cost pc : Nat) (s : List Nat) :=
  next p cost ⟨pc,s,p.cpu.memory⟩ p.journal

def Walk (p : Process) (cost pc : Nat) (s : List Nat) :=
  Gate.Linear p cost (skip p cost pc s)

def Follows (p : Process) (ret d : Nat) (xs : List Nat) (cost : Nat) (ok : Bool) :=
  if ok then Walk p cost ret xs
  else ∃ ys, ys.length ≤ 1022 ∧ Walk p cost d ys

theorem Follows.prepend (pre : Walk p n pc s)
    (post : Follows (skip p n pc s) ret d xs k yes) :
    Follows p ret d xs (n+k) yes := by
  unfold Follows at *
  unfold Walk at *
  split at post
  next ok =>
    rw [ite_eq_left ok]
    simpa only [skip,next,Nat.sub_sub] using pre.trans post
  next no =>
    rw [ite_eq_right no]
    obtain ⟨ys,width,h⟩ := post
    exact ⟨ys,width,by simpa only [skip,next,Nat.sub_sub] using pre.trans h⟩

theorem Follows.eval (deny : Gate.Deny (image p) d)
    (h : Follows p ret d xs k yes) (j : State) :
    Execution.eval j p =
      if yes then
        if p.env.gas < k then some ⟨j,.exception,0,p.observations⟩
        else Execution.eval j (skip p k ret xs)
      else Gate.rejected j p (k+5) := by
  unfold Follows Walk at h
  split at h
  next ok =>
    rw [ite_eq_left ok]
    split
    · exact h.low (by assumption) j
    next paid => exact h.paid (Nat.le_of_not_lt paid) j
  next no =>
    rw [ite_eq_right no]
    obtain ⟨ys,width,h⟩ := h
    exact Gate.Deny.linear (q:=skip p k d ys) deny h rfl width j

theorem status (start : p.cpu.pc = pc) (stack : p.cpu.stack = (if yes then 1 else 0)::s)
    (ok : Region.sees (image p) pc [.op 21,.lit 1 d,.op 87] = true)
    (valid : d ∈ EVM.jumpdests (image p)) (width : s.length ≤ 1022) :
    Walk p 16 (if yes then pc+4 else d) s := by
  have path := StaticRead.guardStatus (s:=s) (Pure.input p.env) p.cpu.memory ok valid width yes
  conv at path => arg 3; rw [←start,←stack]
  exact Gate.Linear.pure (p:=p) path

theorem label (start : p.cpu.pc = pc) (stack : p.cpu.stack = s)
    (ok : Region.sees (image p) pc [.op 91] = true) (width : s.length ≤ 1024) :
    Walk p 1 (pc+1) s := by
  simp only [Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
  have path : EVM.Path (image p) (Pure.input p.env) ⟨pc,s,p.cpu.memory⟩ 1 ⟨pc+1,s,p.cpu.memory⟩ := by
    refine EVM.Path.first (g:=1) ?_ (by simp;omega) (.refl _)
    simp only [EVM.step,ok]
  conv at path => arg 3;rw [←start,←stack]
  exact Gate.Linear.pure (p:=p) path

theorem jump (start : p.cpu.pc = pc) (stack : p.cpu.stack = s)
    (ok : Region.sees (image p) pc [.lit 2 a,.op 86] = true)
    (valid : a ∈ EVM.jumpdests (image p)) (width : s.length ≤ 1023) :
    Walk p 11 a s := by
  simp only [Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
  obtain ⟨⟨push,arg⟩,jmp⟩ := ok
  have path : EVM.Path (image p) (Pure.input p.env) ⟨pc,s,p.cpu.memory⟩ 11 ⟨a,s,p.cpu.memory⟩ := by
    refine EVM.Path.first (Region.push2 push arg) (by simp;omega) ?_
    refine EVM.Path.first (g:=8) ?_ (by simp;omega) (.refl _)
    simp only [EVM.step,jmp,ite_eq_left valid]
  conv at path => arg 3; rw [←start,←stack]
  exact Gate.Linear.pure (p:=p) path

theorem acknowledge (start : p.cpu.pc = pc) (stack : p.cpu.stack = ret::xs)
    (ok : Region.sees (image p) pc [.op 91,.op 86] = true)
    (valid : ret ∈ EVM.jumpdests (image p)) (width : xs.length ≤ 1023) :
    Walk p 9 ret xs := by
  simp only [Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
  obtain ⟨mark,jmp⟩ := ok
  have path : EVM.Path (image p) (Pure.input p.env) ⟨pc,ret::xs,p.cpu.memory⟩ 9 ⟨ret,xs,p.cpu.memory⟩ := by
    refine EVM.Path.first (g:=1) (b:=⟨pc+1,ret::xs,p.cpu.memory⟩) ?_ (by simp;omega) ?_
    · simp only [EVM.step,mark]
    refine EVM.Path.first (g:=8) ?_ (by simp;omega) (.refl _)
    simp only [EVM.step,jmp,ite_eq_left valid]
  conv at path => arg 3; rw [←start,←stack]
  exact Gate.Linear.pure (p:=p) path

theorem loadFirst {c : EVM.Bytes} {i : EVM.Input} {m : EVM.Bytes}
    (load : (c[pc]?.getD 0).toNat = 81) (room : 32 ≤ m.length) :
    EVM.step c i ⟨pc,0::s,m⟩ = .next 3 ⟨pc+1,EVM.read 32 m::s,m⟩ := by
  have len : (m.take 32).length = 32 := by rw [List.length_take,Nat.min_eq_left room]
  have ident : EVM.put m 0 (EVM.slice m 0 32) = m := by
    have nonempty : (m.take 32).isEmpty = false :=
      List.isEmpty_eq_false_iff.mpr (fun bad => by rw [bad] at len; contradiction)
    simp [EVM.put,EVM.slice,len,nonempty]
  have price : EVM.expand m 0 32 = 0 := by
    simp [EVM.expand,EVM.memCost,EVM.words]; omega
  simp only [EVM.step,load,price,ident,List.drop_zero]

/-- Merge the canonical true word with the EVM status before checking
    RETURNDATASIZE. This reads only the caller's already allocated output slot. -/
theorem checkedWord (start : p.cpu.pc = pc)
    (stack : p.cpu.stack = (if yes then 1 else 0)::s)
    (ok : Region.sees (image p) pc [.op 95,.op 81,.lit 1 1,.op 20,.op 22] = true)
    (room : 32 ≤ p.cpu.memory.length) (width : s.length ≤ 1019) :
    Walk p 14 (pc+6)
      ((if yes && decide (EVM.read 32 p.cpu.memory = 1) then 1 else 0)::s) := by
  simp only [Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
  obtain ⟨zero,load,⟨push,value⟩,eq,andOp⟩ := ok
  let m := p.cpu.memory
  let w := EVM.read 32 m
  let flag := if yes then 1 else 0
  have path : EVM.Path (image p) (Pure.input p.env) ⟨pc,flag::s,m⟩ 14
      ⟨pc+6,(if yes && decide (w = 1) then 1 else 0)::s,m⟩ := by
    refine EVM.Path.first (g:=2) (b:=⟨pc+1,0::flag::s,m⟩) ?_ (by simp;omega) ?_
    · simp only [EVM.step,zero]
    refine EVM.Path.first (loadFirst load room) (by simp;omega) ?_
    refine EVM.Path.first (Proof.Steps.push1 push value) (by simp;omega) ?_
    refine EVM.Path.first (g:=3) (b:=⟨pc+5,EVM.flag (1=w)::flag::s,m⟩) ?_ (by simp;omega) ?_
    · simp only [EVM.step,eq];rfl
    refine EVM.Path.first (g:=3) ?_ (by simp;omega) (.refl _)
    simp only [EVM.step,andOp]
    change EVM.Action.next 3 ⟨pc+6,(EVM.flag (1=w) &&& flag)::s,m⟩ = _
    cases yes <;> by_cases h : 1 = w <;> simp [flag,EVM.flag,h,eq_comm (a:=w)]
  conv at path => arg 3; unfold flag; rw [←start,←stack]
  exact Gate.Linear.pure (p:=p) path

theorem guardTrue (start : p.cpu.pc = pc) (stack : p.cpu.stack = s)
    (ok : Region.sees (image p) pc [.op 95,.op 81,.lit 1 1,.op 24,.lit 1 d,.op 87] = true)
    (valid : d ∈ EVM.jumpdests (image p)) (room : 32 ≤ p.cpu.memory.length)
    (width : s.length ≤ 1022) :
    Walk p 24 (if EVM.read 32 p.cpu.memory = 1 then pc+8 else d) s := by
  simp only [Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
  obtain ⟨zero,load,⟨push,value⟩,xor,⟨pushD,toD⟩,jmp⟩ := ok
  let m := p.cpu.memory
  let w := EVM.read 32 m
  have path : EVM.Path (image p) (Pure.input p.env) ⟨pc,s,m⟩ 24
      ⟨if w = 1 then pc+8 else d,s,m⟩ := by
    refine EVM.Path.first (g:=2) (b:=⟨pc+1,0::s,m⟩) ?_ (by simp;omega) ?_
    · simp only [EVM.step,zero]
    refine EVM.Path.first (g:=3) (b:=⟨pc+2,w::s,m⟩) ?_ (by simp;omega) ?_
    · exact loadFirst load room
    refine EVM.Path.first (Proof.Steps.push1 push value) (by simp;omega) ?_
    refine EVM.Path.first (g:=3) (b:=⟨pc+5,(1 ^^^ w)::s,m⟩) ?_ (by simp;omega) ?_
    · simp only [EVM.step,xor]
    refine EVM.Path.first (Proof.Steps.push1 pushD toD) (by simp;omega) ?_
    have eq : (1 ^^^ w = 0) ↔ w = 1 := by rw [Proof.xor_zero,eq_comm]
    simp only [←eq]
    exact EVM.Path.first (Proof.Steps.conditional jmp valid) (by simp;omega) (.refl _)
  conv at path => arg 3; rw [←start,←stack]
  exact Gate.Linear.pure (p:=p) path

theorem ifEmpty (start : p.cpu.pc = pc) (stack : p.cpu.stack = a::s)
    (ok : Region.sees (image p) pc [.op 80,.op 61,.op 21,.lit 2 k,.op 87] = true)
    (valid : k ∈ EVM.jumpdests (image p)) (width : s.length ≤ 1022) :
    Walk p 20 (if p.returnData.length = 0 then k else pc+7) s := by
  simp only [Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
  obtain ⟨pop,size,zero,⟨push,toK⟩,jmp⟩ := ok
  let m := p.cpu.memory
  let n := p.returnData.length
  let b := skip p 2 (pc+1) s
  have drop : Gate.Linear p 2 b := by
    have path : EVM.Path (image p) (Pure.input p.env) ⟨pc,a::s,m⟩ 2 ⟨pc+1,s,m⟩ := by
      refine EVM.Path.first (g:=2) ?_ (by simp;omega) (.refl _)
      simp only [EVM.step,pop]
    conv at path => arg 3;rw [←start,←stack]
    exact Gate.Linear.pure (p:=p) path
  let e := skip b 2 (pc+2) (n::s)
  have read : Gate.Linear b 2 e :=
    Gate.Linear.step (step_returndatasize (p:=b) size) (by decide) (by change (n::s).length ≤ _;simp;omega)
  have path : EVM.Path (image p) (Pure.input p.env) ⟨pc+2,n::s,m⟩ 16
      ⟨if n = 0 then k else pc+7,s,m⟩ := by
    refine EVM.Path.first (g:=3) (b:=⟨pc+3,EVM.flag (n = 0)::s,m⟩) ?_ (by simp;omega) ?_
    · simp only [EVM.step,zero]
    have instr := Region.push2 (i:=Pure.input p.env) (m:=m) (xs:=EVM.flag (n = 0)::s) push toK
    refine EVM.Path.first instr (by simp;omega) ?_
    have branch := Proof.Steps.conditional (i:=Pure.input p.env) (mem:=m) (s:=s)
      (x:=EVM.flag (n = 0)) jmp valid
    by_cases nz : n = 0 <;> simp only [EVM.flag,nz,ite_true,ite_false] at branch ⊢ <;>
      exact EVM.Path.first branch (by simp;omega) (.refl _)
  simpa only [Walk,skip,b,e,next,m,n,Nat.sub_sub] using
    (drop.trans read).trans (Gate.Linear.pure (p:=e) path)

end FormalEVM.World.Execution.AbiCall

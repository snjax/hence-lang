import FormalEVM.World.PeerCall
import FormalEVM.World.Gate
import FormalEVM.World.Boundary
import FormalEVM.Proof.Arithmetic

/-! Shared first-word postcondition of GAS CALL and GAS STATICCALL.
    The result guard checks the status and the actual return-data length
    before any stale memory left by a short result can be consumed. -/
namespace FormalEVM.World.Execution
open Calls

namespace PeerCall
set_option maxRecDepth 8000
set_option maxHeartbeats 600000

/-- The guard begins two bytes after GAS. -/
structure Guard (c : Bytes) (pc reject : Nat) : Prop where
  zero : (c[pc+2]?.getD 0).toNat = 0x15
  push : (c[pc+3]?.getD 0).toNat = 0x60
  width : EVM.read 1 (c.drop (pc+4)) = 32
  size : (c[pc+5]?.getD 0).toNat = 0x3d
  lt : (c[pc+6]?.getD 0).toNat = 0x10
  combine : (c[pc+7]?.getD 0).toNat = 0x17
  target : (c[pc+8]?.getD 0).toNat = 0x60
  address : EVM.read 1 (c.drop (pc+9)) = reject
  jump : (c[pc+10]?.getD 0).toNat = 0x57
  valid : reject ∈ EVM.jumpdests c
  deny : Gate.Deny c reject

def result (ex : Exit) : Option Nat :=
  match Wire.decode .uint ex with
  | .value x => some x
  | _ => none

theorem result_eq (ex : Exit) :
    result ex = if ex.success = true ∧ 32 ≤ (data ex).length
      then some (EVM.read 32 (data ex)) else none := by
  cases ex with
  | returned bs =>
    by_cases full : 32 ≤ bs.length
    · simp [result,Balance.decode full,Exit.success,data,full]
    · have short : bs.length < 32 := Nat.lt_of_not_le full
      simp [result,Wire.decode,Exit.success,data,short]
      by_cases z : bs = [] <;> simp [z,short]
  | _ => rfl

/-- q is the first state after the call, at ISZERO. -/
def proceed (q : Process) (rest : List Nat) : Process :=
  next q 27 ⟨q.cpu.pc+9,rest,q.cpu.memory⟩ q.journal

def settle (j : State) (q : Process) (rest : List Nat) (ex : Exit) : Option Outcome :=
  if (result ex).isSome then
    if q.env.gas < 27 then some ⟨j,.exception,0,q.observations⟩ else eval j (proceed q rest)
  else if q.env.gas < 32 then some ⟨j,.exception,0,q.observations⟩
  else some ⟨j,.reverted [],q.env.gas-32,q.observations⟩

variable {c : Bytes} {pc reject : Nat} {rest : List Nat} {q p : Process} {target : Address}
  {value : Nat} {args : Bytes} {a : Outcome}

private theorem Guard.branch (g : Guard c pc reject) (i : EVM.Input) (m : Bytes) (ex : Exit)
    (room : rest.length ≤ 1021) :
    EVM.Path c i ⟨pc+6,(data ex).length::32::EVM.flag ((if ex.success then 1 else 0) = 0)::rest,m⟩
      19 ⟨if (result ex).isSome then pc+11 else reject,rest,m⟩ := by
  let f := EVM.flag ((if ex.success then 1 else 0) = 0)
  let bad := EVM.flag ((data ex).length < 32) ||| f
  have eq : (if bad = 0 then pc+11 else reject) =
      (if (result ex).isSome then pc+11 else reject) := by
    simp only [result_eq,bad,f,Nat.or_eq_zero_iff,Proof.flag_zero]
    cases h : ex.success <;> simp
  rw [←eq]
  refine EVM.Path.first (g:=3)
    (b:=⟨pc+7,EVM.flag ((data ex).length < 32)::f::rest,m⟩) ?_ (by simp;omega) ?_
  · simp only [EVM.step,g.lt]; rfl
  refine EVM.Path.first (g:=3) (b:=⟨pc+8,bad::rest,m⟩) ?_ (by simp;omega) ?_
  · simp only [EVM.step,g.combine]; rfl
  refine EVM.Path.first (Proof.Steps.push1 g.target g.address) (by simp;omega) ?_
  exact EVM.Path.first (Proof.Steps.conditional g.jump g.valid) (by simp;omega) (.refl _)

theorem Guard.route (g : Guard (image q) pc reject) (ex : Exit) (start : q.cpu.pc = pc+2)
    (stack : q.cpu.stack = (if ex.success then 1 else 0)::rest)
    (raw : q.returnData = data ex) (room : rest.length ≤ 1021) :
    Gate.Linear q 27 (next q 27
      ⟨if (result ex).isSome then pc+11 else reject,rest,q.cpu.memory⟩ q.journal) := by
  let f := EVM.flag ((if ex.success then 1 else 0) = 0)
  let a := next q 6 ⟨pc+5,32::f::rest,q.cpu.memory⟩ q.journal
  let b := next a 2 ⟨pc+6,(data ex).length::32::f::rest,q.cpu.memory⟩ a.journal
  have first : Gate.Linear q 6 a := by
    apply Gate.Linear.pure
    rw [show q.cpu = ⟨pc+2,(if ex.success then 1 else 0)::rest,q.cpu.memory⟩ from
      by rw [←start,←stack]]
    refine EVM.Path.first (g:=3) (b:=⟨pc+3,f::rest,q.cpu.memory⟩) ?_ (by simp;omega) ?_
    · simp only [EVM.step,g.zero]; rfl
    exact EVM.Path.first (Proof.Steps.push1 g.push g.width) (by simp;omega) (.refl _)
  have second : Gate.Linear a 2 b := by
    have step := step_returndatasize (p:=a) g.size
    rw [show a.returnData = data ex from raw] at step
    exact Gate.Linear.step step (by decide) (by simp;omega)
  have last : EVM.Path (image b) (Pure.input b.env) b.cpu 19
      ⟨if (result ex).isSome then pc+11 else reject,rest,q.cpu.memory⟩ :=
    g.branch _ _ _ room
  simpa only [a,b,next,Nat.sub_sub] using (first.trans second).trans (Gate.Linear.pure last)

theorem Guard.check (g : Guard (image q) pc reject) (j : State) (ex : Exit)
    (start : q.cpu.pc = pc+2) (stack : q.cpu.stack = (if ex.success then 1 else 0)::rest)
    (raw : q.returnData = data ex) (room : rest.length ≤ 1021) :
    eval j q = settle j q rest ex := by
  have first := g.route ex start stack raw room
  unfold settle
  split
  next ok =>
    rw [ite_eq_left ok] at first
    split
    · exact first.low (by assumption) j
    next gas =>
      rw [first.paid (Nat.le_of_not_lt gas) j,proceed,start]
  next bad =>
    rw [ite_eq_right bad] at first
    let r := next q 27 ⟨reject,rest,q.cpu.memory⟩ q.journal
    have path : EVM.Path (image r) (Pure.input r.env) r.cpu 5
        ⟨reject+3,0::0::rest,q.cpu.memory⟩ := g.deny.path _ _ _ (by omega)
    have trace := first.trans (Gate.Linear.pure path)
    split
    · exact trace.low (by assumption) j
    next gas =>
      rw [trace.paid (Nat.le_of_not_lt gas) j]
      let last := next r 5 ⟨reject+3,0::0::rest,q.cpu.memory⟩ r.journal
      have stop : EVM.step (image last) (Pure.input last.env) last.cpu = .halt 0 true [] := by
        change EVM.step (image q) _ ⟨reject+3,0::0::rest,q.cpu.memory⟩ = _
        simp only [EVM.step,g.deny.revert]; rfl
      simpa only [last,r,next,Nat.sub_sub,Nat.sub_zero,close,Exit.success,↓reduceIte,Bool.false_eq_true] using
        halt (halt_pure stop (Nat.zero_le _)) j

theorem Site.checked (h : Site p target value args rest) (g : Guard (image p) p.cpu.pc reject)
    (j : State) :
    eval j p =
      if invalid p target value then some ⟨j,.exception,0,p.observations⟩
      else if denied p value then settle j (declined p target value rest) rest .refused
      else (run (entry p target value) (child p target value args)).bind
        (fun a => settle j (finish p target value args rest a) rest a.exit) := by
  rw [h.execute]
  split
  · rfl
  split
  · exact Guard.check (q:=declined p target value rest) g j .refused rfl rfl rfl
      (Nat.le_trans h.width (by decide))
  cases ran : run (entry p target value) (child p target value args) with
  | none => rfl
  | some a =>
    have same : Guard (image (finish p target value args rest a)) p.cpu.pc reject := by
      rw [image_eq ran]; exact g
    exact Guard.check same j a.exit rfl rfl rfl (Nat.le_trans h.width (by decide))

end PeerCall

namespace PeerCall

theorem reply {ex : Exit} {n : Nat} :
    result ex = some n ↔ (Wire.decode .uint ex).reply = .returned n := by
  unfold result
  cases Wire.decode .uint ex <;> simp [Wire.Decoded.reply]

theorem word {ex : Exit} {n : Nat} (ok : result ex = some n) (p : Process) :
    EVM.read 32 (memory p ex) = n := by
  rw [result_eq] at ok
  split at ok
  next full => exact (StaticRead.copied p ex full.2).trans (Option.some.inj ok)
  contradiction

theorem mload {a : Outcome} {n : Nat} (ok : result a.exit = some n)
    (p : Process) (target : Address) (value : Nat) (args : Bytes) (rest : List Nat) :
    EVM.read 32 (proceed (finish p target value args rest a) rest).cpu.memory = n :=
  word ok p

end PeerCall

namespace StaticRead
open PeerCall (result Guard proceed settle)

theorem Site.checkedWord {p : Process} {target : Address} {args : Bytes} {rest : List Nat}
    {reject : Nat} (h : Site p target args rest) (g : Guard (image p) p.cpu.pc reject)
    (j : State) :
    eval j p =
      if p.env.gas < fee p target then some ⟨j,.exception,0,p.observations⟩
      else if p.journal.depth+1 > 1024 then settle j (declined p target rest) rest .refused
      else (run (entry p target) (child p target args)).bind
        (fun a => settle j (finish p target args rest a) rest a.exit) := by
  rw [h.execute]
  split
  · rfl
  split
  · exact Guard.check (q:=declined p target rest) g j .refused rfl rfl rfl
      (Nat.le_trans h.width (by decide))
  cases ran : run (entry p target) (child p target args) with
  | none => rfl
  | some a =>
    have same : Guard (image (finish p target args rest a)) p.cpu.pc reject := by
      rw [image_eq ran]; exact g
    exact Guard.check same j a.exit rfl rfl rfl (Nat.le_trans h.width (by decide))

theorem mload {a : Outcome} {n : Nat} (ok : result a.exit = some n)
    (p : Process) (target : Address) (args : Bytes) (rest : List Nat) :
    EVM.read 32 (proceed (finish p target args rest a) rest).cpu.memory = n :=
  PeerCall.word ok p

end StaticRead
end FormalEVM.World.Execution

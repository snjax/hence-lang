import FormalEVM.World.StaticRead
import FormalEVM.World.Segment
import FormalEVM.Proof.Arithmetic
import FormalEVM.Proof.Steps
import FormalEVM.Proof.MemOps

/-! Full address decoding after STATICCALL. Both failure edges use the
    same empty revert. The caller decides whether address zero is useful. -/
namespace FormalEVM.World.Execution.StaticRead
open Calls Segment
set_option maxRecDepth 9000
set_option maxHeartbeats 200000

/-- pc points to ISZERO just after the call. -/
structure Guard (c : Bytes) (pc reject : Nat) : Prop where
  zero : (c[pc]?.getD 0).toNat = 0x15
  push : (c[pc+1]?.getD 0).toNat = 0x60
  size : EVM.read 1 (c.drop (pc+2)) = 32
  ret : (c[pc+3]?.getD 0).toNat = 0x3d
  lt : (c[pc+4]?.getD 0).toNat = 0x10
  orOp : (c[pc+5]?.getD 0).toNat = 0x17
  pushFail : (c[pc+6]?.getD 0).toNat = 0x60
  dst : EVM.read 1 (c.drop (pc+7)) = reject
  jump : (c[pc+8]?.getD 0).toNat = 0x57
  addr : (c[pc+9]?.getD 0).toNat = 0x5f
  load : (c[pc+10]?.getD 0).toNat = 0x51
  copy : (c[pc+11]?.getD 0).toNat = 0x80
  bits : (c[pc+12]?.getD 0).toNat = 0x60
  count : EVM.read 1 (c.drop (pc+13)) = 160
  shr : (c[pc+14]?.getD 0).toNat = 0x1c
  pushDirty : (c[pc+15]?.getD 0).toNat = 0x60
  dirty : EVM.read 1 (c.drop (pc+16)) = reject
  jumpDirty : (c[pc+17]?.getD 0).toNat = 0x57
  valid : reject ∈ EVM.jumpdests c
  dest : (c[reject]?.getD 0).toNat = 0x5b
  offset : (c[reject+1]?.getD 0).toNat = 0x5f
  empty : (c[reject+2]?.getD 0).toNat = 0x5f
  revert : (c[reject+3]?.getD 0).toNat = 0xfd

variable {c m : Bytes} {pc reject : Nat} {rest : List Nat} {p q : Process}

private theorem Guard.gatePath (h : Guard c pc reject) (i : EVM.Input) (ok : Bool)
    (len : Nat) (width : rest.length ≤ 1018) :
    EVM.Path c i ⟨pc+4,len::32::EVM.flag ((if ok then 1 else 0) = 0)::rest,m⟩ 19
      ⟨if ok = true ∧ 32 ≤ len then pc+9 else reject,rest,m⟩ := by
  let f := EVM.flag ((if ok then 1 else 0) = 0)
  let bad := EVM.flag (len < 32) ||| f
  have eq : (if bad = 0 then (pc+8)+1 else reject) =
      (if ok = true ∧ 32 ≤ len then pc+9 else reject) := by
    simp only [bad,f,Nat.or_eq_zero_iff,Proof.flag_zero]
    cases ok <;> simp
  rw [←eq]
  refine EVM.Path.first (g:=3) (b:=⟨pc+5,EVM.flag (len < 32)::f::rest,m⟩)
    (by simp only [EVM.step,h.lt];rfl) (by simp;omega) ?_
  refine EVM.Path.first (g:=3) (b:=⟨pc+6,bad::rest,m⟩)
    (by simp only [EVM.step,h.orOp];rfl) (by simp;omega) ?_
  refine EVM.Path.first (Proof.Steps.push1 h.pushFail h.dst) (by simp;omega) ?_
  exact EVM.Path.first (Proof.Steps.conditional h.jump h.valid) (by simp;omega) (.refl _)

private theorem Guard.gate (h : Guard (image q) pc reject) (ok : Bool)
    (cpu : q.cpu = ⟨pc,(if ok then 1 else 0)::rest,m⟩) (width : rest.length ≤ 1018) :
    Segment q 27 ⟨if ok = true ∧ 32 ≤ q.returnData.length then pc+9 else reject,rest,m⟩ := by
  let f := EVM.flag ((if ok then 1 else 0) = 0)
  let b : EVM.Frame := ⟨pc+3,32::f::rest,m⟩
  have first : Segment q 6 b := by
    apply Segment.plain
    rw [cpu]
    refine EVM.Path.first (g:=3) (b:=⟨pc+1,f::rest,m⟩)
      (by simp only [EVM.step,h.zero];rfl) (by simp;omega) ?_
    exact EVM.Path.first (Proof.Steps.push1 h.push h.size) (by simp;omega) (.refl _)
  let z := after q 6 b
  have readSize : Segment z 2 ⟨pc+4,q.returnData.length::32::f::rest,m⟩ := by
    have op : opcode z = 0x3d := h.ret
    exact Segment.single (step_returndatasize op) (by decide) (by simp;omega)
  exact first.trans (readSize.trans (Segment.plain (h.gatePath _ ok _ width)))

private theorem Guard.checkAddress (h : Guard c pc reject) (i : EVM.Input)
    (width : rest.length ≤ 1018) (room : 0+32 ≤ m.length) (x : Nat) (read : EVM.read 32 m = x) :
    EVM.Path c i ⟨pc+9,rest,m⟩ 27 ⟨if x < 2^160 then pc+18 else reject,x::rest,m⟩ := by
  have eq : (if (x >>> 160) = 0 then (pc+17)+1 else reject) =
      (if x < 2^160 then pc+18 else reject) := by
    simp only [Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff_lt (by decide : 0 < (2 : Nat)^160)]
  rw [←eq]
  refine EVM.Path.first (g:=2) (b:=⟨pc+10,0::rest,m⟩)
    (by simp only [EVM.step,h.addr]) (by simp;omega) ?_
  refine EVM.Path.first (EVM.loadPaid h.load room read) (by simp;omega) ?_
  refine EVM.Path.first (g:=3) (b:=⟨pc+12,x::x::rest,m⟩)
    (by simp only [EVM.step,h.copy];rfl) (by simp;omega) ?_
  refine EVM.Path.first (Proof.Steps.push1 h.bits h.count) (by simp;omega) ?_
  refine EVM.Path.first (g:=3) (b:=⟨pc+15,(x >>> 160)::x::rest,m⟩)
    (by simp only [EVM.step,h.shr]) (by simp;omega) ?_
  refine EVM.Path.first (Proof.Steps.push1 h.pushDirty h.dirty) (by simp;omega) ?_
  exact EVM.Path.first (Proof.Steps.conditional h.jumpDirty h.valid) (by simp;omega) (.refl _)

private theorem Guard.rejectPath (h : Guard c pc reject) (i : EVM.Input)
    (width : rest.length ≤ 1019) :
    EVM.Path c i ⟨reject,rest,m⟩ 5 ⟨reject+3,0::0::rest,m⟩ := by
  refine EVM.Path.first (g:=1) (b:=⟨reject+1,rest,m⟩)
    (by simp only [EVM.step,h.dest]) (by simp;omega) ?_
  refine EVM.Path.first (g:=2) (b:=⟨reject+2,0::rest,m⟩)
    (by simp only [EVM.step,h.offset]) (by simp;omega) ?_
  exact EVM.Path.first (g:=2) (by simp only [EVM.step,h.empty]) (by simp;omega) (.refl _)

def value : Wire.Decoded → Option Nat
  | .value x => some x
  | _ => none

def answer (ex : Exit) := value (Wire.decode .address ex)

def addressCost (ex : Exit) : Nat :=
  if ex.success = true ∧ 32 ≤ (data ex).length then
    if EVM.read 32 (data ex) < 2^160 then 54 else 59
  else 32

theorem answer_eq (ex : Exit) :
    answer ex = if ex.success = true ∧ 32 ≤ (data ex).length then
      if EVM.read 32 (data ex) < 2^160 then some (EVM.read 32 (data ex)) else none
    else none := by
  cases ex with
  | returned raw =>
    by_cases len : 32 ≤ raw.length
    · have ne := List.isEmpty_eq_false_iff.mpr (show raw ≠ [] by intro h;rw [h] at len;contradiction)
      have ok : Wire.decode .address (.returned raw) =
          if EVM.read 32 raw < 2^160 then .value (EVM.read 32 raw) else .malformed raw := by
        simp [Wire.decode,DSL.Ty.fits,ne,Nat.not_lt_of_ge len]
      rw [answer,ok,apply_ite value]
      simp only [value,Exit.success,data,len,true_and,↓reduceIte]
      rfl
    · have short := Nat.lt_of_not_le len
      by_cases empty : raw.isEmpty <;> simp [answer,value,Wire.decode,Exit.success,data,len,short,empty]
  | _ => rfl

theorem clean {ex : Exit} {x : Nat} (h : answer ex = some x) : x < 2^160 := by
  rw [answer_eq] at h
  generalize EVM.read 32 (data ex) = y at h
  split at h
  · split at h
    · rw [←Option.some.inj h];assumption
    · contradiction
  · contradiction

def proceed (q : Process) (rest : List Nat) (x : Nat) : Process :=
  after q 54 ⟨q.cpu.pc+18,x::rest,q.cpu.memory⟩

def settle (j : State) (q : Process) (rest : List Nat) (ex : Exit) : Option Outcome :=
  if q.env.gas < addressCost ex then some ⟨j,.exception,0,q.observations⟩
  else match answer ex with
  | some x => eval j (proceed q rest x)
  | none => some ⟨j,.reverted [],q.env.gas - addressCost ex,q.observations⟩

private theorem Guard.failed (h : Guard (image q) pc reject) (j : State)
    (width : rest.length ≤ 1019) {cost : Nat} (path : Segment q cost ⟨reject,rest,m⟩) :
    eval j q = if q.env.gas < cost+5 then some ⟨j,.exception,0,q.observations⟩
      else some ⟨j,.reverted [],q.env.gas - (cost+5),q.observations⟩ := by
  have joined := path.trans (Segment.plain (h.rejectPath _ width))
  have stop : EVM.step (image q) (Pure.input q.env) ⟨reject+3,0::0::rest,m⟩ = .halt 0 true [] := by
    simp only [EVM.step,h.revert]; rfl
  exact joined.halt stop j

theorem Guard.check (h : Guard (image q) pc reject) (j : State) (ex : Exit)
    (atPC : q.cpu.pc = pc) (stack : q.cpu.stack = (if ex.success then 1 else 0)::rest)
    (width : rest.length ≤ 1018) (ret : q.returnData = data ex) (room : 32 ≤ q.cpu.memory.length)
    (copied : 32 ≤ (data ex).length → EVM.read 32 q.cpu.memory = EVM.read 32 (data ex)) :
    eval j q = settle j q rest ex := by
  have cpu : q.cpu = ⟨pc,(if ex.success then 1 else 0)::rest,q.cpu.memory⟩ := by
    rw [←atPC,←stack]
  have gate := h.gate ex.success cpu width
  rw [ret] at gate
  simp only [settle,addressCost,answer_eq]
  generalize word : EVM.read 32 (data ex) = x
  by_cases full : ex.success = true ∧ 32 ≤ (data ex).length
  · rw [ite_eq_left full] at gate
    have joined := gate.trans (Segment.plain (h.checkAddress _ width room x ((copied full.2).trans word)))
    by_cases valid : x < 2^160
    · rw [ite_eq_left valid] at joined
      simp only [full,valid,true_and,↓reduceIte]
      by_cases low : q.env.gas < 54
      · rw [ite_eq_left low];exact joined.low low j
      · rw [ite_eq_right low,joined.paid (Nat.le_of_not_lt low),proceed,atPC]
    · rw [ite_eq_right valid] at joined
      simp only [full,valid,true_and,↓reduceIte]
      exact h.failed j (by simp;omega) joined
  · rw [ite_eq_right full] at gate
    simp only [full,↓reduceIte]
    exact h.failed j (by omega) gate

variable {target : Address} {args : Bytes}

theorem Site.checked (h : Site p target args rest)
    (g : Guard (image p) (p.cpu.pc+2) reject) (j : State) :
    eval j p = if p.env.gas < fee p target then some ⟨j,.exception,0,p.observations⟩
      else if p.journal.depth+1 > 1024 then settle j (declined p target rest) rest .refused
      else (run (entry p target) (child p target args)).bind
        (fun a => settle j (finish p target args rest a) rest a.exit) := by
  have enough := Nat.le_trans h.room (padded p)
  rw [h.execute]
  split
  · rfl
  split
  · apply Guard.check (q:=declined p target rest) g j .refused rfl rfl h.width rfl
    · exact (buffer_length p).symm ▸ enough
    · intro short;contradiction
  cases ran : run (entry p target) (child p target args) with
  | none => rfl
  | some a =>
    have same : Guard (image (finish p target args rest a)) (p.cpu.pc+2) reject := by
      rw [image_eq ran]; exact g
    exact Guard.check same j a.exit rfl rfl h.width rfl
      (by change 32 ≤ (memory p a.exit).length;rw [memory_length h.room];exact enough)
      (copied p a.exit)

end FormalEVM.World.Execution.StaticRead

import Hence.World.WordReturn
import Hence.World.TransferReceipt
import Hence.Proof.MemOps

/-! Validate the actual CALL success flag, return-data length and MLOAD(0)=1,
    reject a false, malformed, or short token reply and return via JUMP. -/
namespace Hence.World.Execution.Transfer
open Calls
set_option maxRecDepth 10000
set_option maxHeartbeats 800000

structure Guard (c : Bytes) (pc reject : Nat) : Prop where
  zero : (c[pc+2]?.getD 0).toNat = 0x15
  push : (c[pc+3]?.getD 0).toNat = 0x60
  width : EVM.read 1 (c.drop (pc+4)) = 32
  size : (c[pc+5]?.getD 0).toNat = 0x3d
  lt : (c[pc+6]?.getD 0).toNat = 0x10
  combine : (c[pc+7]?.getD 0).toNat = 0x17
  offset : (c[pc+8]?.getD 0).toNat = 0x5f
  load : (c[pc+9]?.getD 0).toNat = 0x51
  pushBool : (c[pc+10]?.getD 0).toNat = 0x60
  truth : EVM.read 1 (c.drop (pc+11)) = 1
  xor : (c[pc+12]?.getD 0).toNat = 0x18
  merge : (c[pc+13]?.getD 0).toNat = 0x17
  target : (c[pc+14]?.getD 0).toNat = 0x60
  address : EVM.read 1 (c.drop (pc+15)) = reject
  branch : (c[pc+16]?.getD 0).toNat = 0x57
  jump : (c[pc+17]?.getD 0).toNat = 0x56
  valid : reject ∈ EVM.jumpdests c
  deny : Gate.Deny c reject

variable {c : Bytes} {pc reject ret : Nat} {xs : List Nat} {p q : Process} {token : Address}
  {r : Request} {ok : Bool}

private theorem Guard.branchPath (g : Guard c pc reject) (i : EVM.Input) (m : Bytes)
    (ex : Exit) (rest : List Nat) (room : rest.length ≤ 1021)
    (criterion : ok = true ↔ ex.success = true ∧ 32 ≤ (data ex).length ∧ EVM.read 32 m = 1) :
    EVM.Path c i ⟨pc+6,(data ex).length::32::EVM.flag ((if ex.success then 1 else 0) = 0)::rest,m⟩
      (33 + EVM.expand m 0 32) ⟨if ok then pc+17 else reject,rest,EVM.put m 0 (EVM.slice m 0 32)⟩ := by
  let f := EVM.flag ((if ex.success then 1 else 0) = 0)
  let bad := EVM.flag ((data ex).length < 32) ||| f
  let word := EVM.read 32 m
  let stored := EVM.put m 0 (EVM.slice m 0 32)
  let fail := (1 ^^^ word) ||| bad
  have eq : fail = 0 ↔ ok = true := by
    rw [criterion]
    simp only [fail,bad,f,word,Nat.or_eq_zero_iff,Proof.flag_zero,Proof.xor_zero]
    cases h : ex.success <;> simp [eq_comm, and_comm]
  rw [show (if ok then pc+17 else reject) = (if fail = 0 then pc+17 else reject) by simp [eq]]
  refine EVM.Path.first (g:=3)
    (b:=⟨pc+7,EVM.flag ((data ex).length < 32)::f::rest,m⟩) ?_ (by simp;omega) ?_
  · simp only [EVM.step,g.lt]; rfl
  refine EVM.Path.first (g:=3) (b:=⟨pc+8,bad::rest,m⟩) ?_ (by simp;omega) ?_
  · simp only [EVM.step,g.combine]; rfl
  refine EVM.Path.first (Gate.pushZero g.offset) (by simp;omega) ?_
  refine EVM.Path.first (b:=⟨pc+10,word::bad::rest,stored⟩)
    (g:=3 + EVM.expand m 0 32) ?_ (by simp;omega) ?_
  · simp only [EVM.step,g.load]; rfl
  rw [show 33 + EVM.expand m 0 32 - 3 - 3 - 2 - (3 + EVM.expand m 0 32) = 22 by omega]
  refine EVM.Path.first (Proof.Steps.push1 g.pushBool g.truth) (by simp;omega) ?_
  refine EVM.Path.first (g:=3) (b:=⟨pc+13,(1 ^^^ word)::bad::rest,stored⟩) ?_ (by simp;omega) ?_
  · simp only [EVM.step,g.xor]
  refine EVM.Path.first (g:=3) (b:=⟨pc+14,fail::rest,stored⟩) ?_ (by simp;omega) ?_
  · simp only [EVM.step,g.merge]; rfl
  refine EVM.Path.first (Proof.Steps.push1 g.target g.address) (by simp;omega) ?_
  exact EVM.Path.first (Proof.Steps.conditional g.branch g.valid) (by simp;omega) (.refl _)

private theorem Guard.route {rest : List Nat} (g : Guard (image q) pc reject)
    (ex : Exit) (start : q.cpu.pc = pc+2)
    (stack : q.cpu.stack = (if ex.success then 1 else 0)::rest)
    (raw : q.returnData = data ex) (bound : rest.length ≤ 1021)
    (criterion : ok = true ↔ accepted q) :
    Gate.Linear q (41 + EVM.expand q.cpu.memory 0 32)
      (next q (41 + EVM.expand q.cpu.memory 0 32)
        ⟨if ok then pc+17 else reject,rest,EVM.put q.cpu.memory 0 (EVM.slice q.cpu.memory 0 32)⟩
        q.journal) := by
  let f := EVM.flag ((if ex.success then 1 else 0) = 0)
  let a := next q 6 ⟨pc+5,32::f::rest,q.cpu.memory⟩ q.journal
  let b := next a 2 ⟨pc+6,(data ex).length::32::f::rest,q.cpu.memory⟩ a.journal
  have first : Gate.Linear q 6 a := by
    apply Gate.Linear.pure
    rw [show q.cpu = ⟨pc+2,(if ex.success then 1 else 0)::rest,q.cpu.memory⟩ from
      by rw [←start]; rw [←stack]]
    refine EVM.Path.first (g:=3) (b:=⟨pc+3,f::rest,q.cpu.memory⟩) ?_ (by simp;omega) ?_
    · simp only [EVM.step,g.zero]; rfl
    exact EVM.Path.first (Proof.Steps.push1 g.push g.width) (by simp;omega) (.refl _)
  have second : Gate.Linear a 2 b := by
    have step := step_returndatasize (p:=a) g.size
    rw [show a.returnData = data ex from raw] at step
    exact Gate.Linear.step step (by decide) (by simp;omega)
  have last : EVM.Path (image b) (Pure.input b.env) b.cpu
      (33 + EVM.expand q.cpu.memory 0 32)
      ⟨if ok then pc+17 else reject,rest,EVM.put q.cpu.memory 0 (EVM.slice q.cpu.memory 0 32)⟩ := by
    apply g.branchPath _ _ _ _ bound
    rw [criterion,accepted,stack,raw]
    cases ex.success <;> simp
  simpa only [a,b,next,Nat.sub_sub,← Nat.add_assoc] using
    (first.trans second).trans (Gate.Linear.pure last)

/-- On rejection the success jump is never reached, so neither a valid
    return address nor pre-paid output memory is required. -/
theorem Guard.rejects {rest : List Nat} (g : Guard (image q) pc reject)
    (j : State) (ex : Exit) (start : q.cpu.pc = pc+2)
    (stack : q.cpu.stack = (if ex.success then 1 else 0)::rest)
    (raw : q.returnData = data ex) (bound : rest.length ≤ 1021) (bad : ¬ accepted q) :
    eval j q = Gate.rejected j q (46 + EVM.expand q.cpu.memory 0 32) := by
  have path := g.route (ok:=false) ex start stack raw bound (by simp [bad])
  rw [show 46 + EVM.expand q.cpu.memory 0 32 = 41 + EVM.expand q.cpu.memory 0 32 + 5 by omega]
  exact Gate.Deny.linear (s:=rest) (q:=next q (41 + EVM.expand q.cpu.memory 0 32)
    ⟨reject,rest,EVM.put q.cpu.memory 0 (EVM.slice q.cpu.memory 0 32)⟩ q.journal)
    g.deny path rfl (by omega) j

theorem Guard.check (g : Guard (image q) pc reject) (valid : ret ∈ EVM.jumpdests (image q))
    (j : State) (ex : Exit) (start : q.cpu.pc = pc+2)
    (stack : q.cpu.stack = (if ex.success then 1 else 0)::ret::xs)
    (raw : q.returnData = data ex) (room : xs.length ≤ 1020)
    (wide : 32 ≤ q.cpu.memory.length) (criterion : ok = true ↔ accepted q) :
    eval j q = Gate.settle j q ret xs ok 41 8 := by
  have route := g.route ex start stack raw (by simp;omega) criterion
  rw [EVM.paidMemory (off:=0) wide, EVM.reload (off:=0) wide] at route
  exact Gate.checked g.deny route (by simp;omega) (Gate.jump g.jump valid (by omega)) j

theorem Site.checked (h : Site p token r (ret::xs))
    (g : Guard (image p) p.cpu.pc reject) (valid : ret ∈ EVM.jumpdests (image p))
    (j : State) :
    eval j p =
      if p.env.gas < fee p token then some ⟨j,.exception,0,p.observations⟩
      else if p.journal.depth+1 > 1024 then Gate.rejected j (declined p token r (ret::xs)) 46
      else (run (entry p token) (child p token r)).bind
        (fun a => Gate.settle j (finish p token r (ret::xs) a) ret xs
          (decide (Wire.decode .bool a.exit = .value 1)) 41 8) := by
  have room : xs.length ≤ 1020 := by have := h.width; simp at this; omega
  have wide (ex : Exit) : 32 ≤ (Transfer.memory p ex).length := by
    rw [h.memory_length]
    have bound : 32 ≤ r.size := by cases r <;> simp [Request.size]
    have := h.room
    unfold EVM.words
    omega
  rw [h.execute]
  split
  · rfl
  split
  · exact Guard.check (q:=declined p token r (ret::xs)) (xs:=xs) (ok:=false)
      g valid j .refused rfl rfl rfl room (wide .refused)
      (by simp [declined_not_accepted])
  cases ran : run (entry p token) (child p token r) with
  | none => rfl
  | some a =>
    have same := image_eq ran (ret::xs)
    rw [←same] at g valid
    exact Guard.check g valid j a.exit rfl rfl rfl room (wide a.exit)
      (by rw [accepted_iff,decide_eq_true_eq])

end Hence.World.Execution.Transfer

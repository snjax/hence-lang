import FormalEVM.IR.Auto.SetupCall
import FormalEVM.IR.Auto.EmptyReply
import FormalEVM.IR.Auto.WriteWord

/-! Translate the response check and publication to a closed gas formula.
    Run the actual callee. Its failure, effects and return bytes remain visible
    in the receipt even if the parent must restore its initial checkpoint. -/
namespace FormalEVM.IR.Auto.FactoryFinalize
open World.Execution EVM
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

def checked (code : Bytes) (pc : Nat) : Bool :=
  EmptyReply.check code pc && WriteWord.checked code (EmptyReply.after code pc)

def result (code : Bytes) (pc : Nat) (j : State) (p : Process)
    (status addr key : Nat) : Option Outcome :=
  if status = 0 ∨ p.returnData ≠ [] then Gate.rejected j p 26
  else if p.env.gas < 21 then some ⟨j,.exception,0,p.observations⟩
  else
    let q := next p 21 ⟨EmptyReply.after code pc,[addr,key],p.cpu.memory⟩ p.journal
    some (WriteWord.result code (EmptyReply.after code pc) j q key addr)

variable {code mem : Bytes} {pc key status word fuel : Nat} {p : Process} {j : State}

theorem drive (ok : checked code pc = true)
    (img : image p = code) (cpu : p.cpu = ⟨pc,[status,word,key],mem⟩)
    (fits : 32 ≤ mem.length) (room : p.env.gas < fuel) :
    LocalCreate.drive j fuel p = result code pc j p status word key := by
  obtain ⟨branch,store⟩ := Bool.and_eq_true_iff.mp ok
  rw [result]
  by_cases bad : status = 0 ∨ p.returnData ≠ []
  · rw [ite_eq_left bad]
    exact EmptyReply.reject branch img cpu bad room
  rw [ite_eq_right bad,cpu]
  have good := not_or.mp bad
  apply EmptyReply.success branch img cpu good.1 (Classical.byContradiction good.2) room
  intro _ n plenty
  exact WriteWord.drive store img rfl fits plenty

variable {addr : World.Address} {args : Bytes} {off : Nat}

def resumed (p : Process) (addr : World.Address) (key off : Nat) (args : Bytes) (a : Outcome) :=
  resume (AbiCall.ticket p addr args [addr.val,key] off 0) a

def call (code : Bytes) (pc : Nat) (j : State) (p : Process)
    (addr : World.Address) (key off : Nat) (args : Bytes) : Option Outcome :=
  if p.env.gas < AbiCall.fee p addr then some ⟨j,.exception,0,p.observations⟩
  else if p.journal.depth+1 > 1024 then
    Gate.rejected j (AbiCall.declined p addr [addr.val,key]) 26
  else do
    let a ← run (AbiCall.entry p addr) (AbiCall.child p addr args)
    result code pc j (resumed p addr key off args a) (if a.exit.success then 1 else 0) addr.val key

theorem invoke (ok : checked code pc = true) (img : image p = code)
    (atPC : p.cpu.pc+2 = pc) (fits : 32 ≤ p.cpu.memory.length)
    (room : p.env.gas < fuel+2) :
    SetupPayload.invoke p addr args [addr.val,key] off j fuel =
      call code pc j p addr key off args := by
  subst pc
  have large : 32 ≤ (AbiCall.buffer p).length := by
    rw [AbiCall.buffer,StaticRead.buffer_length]
    exact Nat.le_trans fits (StaticRead.padded p)
  have pos : 2 < AbiCall.fee p addr := Balance.fee_pos p addr
  rw [SetupPayload.invoke,call]
  split
  · rfl
  split
  · let q := AbiCall.declined p addr [addr.val,key]
    have left : q.env.gas = p.env.gas - AbiCall.fee p addr := rfl
    exact EmptyReply.reject (Bool.and_eq_true_iff.mp ok).1 (p := q) (addr := addr.val)
      (key := key) (status := 0) (mem := AbiCall.buffer p) img rfl (.inl rfl) (by omega)
  cases ran : run (AbiCall.entry p addr) (AbiCall.child p addr args) with
  | none => rfl
  | some a =>
    let q := resumed p addr key off args a
    have here : image q = code := (AbiCall.image_eq ran [addr.val,key]).trans img
    have cpu : q.cpu = ⟨p.cpu.pc+2, (if a.exit.success then 1 else 0)::[addr.val,key],
        AbiCall.buffer p⟩ := rfl
    have left : q.env.gas = p.env.gas - AbiCall.fee p addr - AbiCall.grant p addr + a.gasLeft := rfl
    have metered := AbiCall.metered ran
    have bound : AbiCall.grant p addr ≤ p.env.gas - AbiCall.fee p addr := Balance.grant_le p addr
    exact drive (p := q) ok here cpu large (by rw [left]; omega)

end FormalEVM.IR.Auto.FactoryFinalize

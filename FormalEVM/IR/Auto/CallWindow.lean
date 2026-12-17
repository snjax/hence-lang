import FormalEVM.World.AbiCall
import FormalEVM.World.LocalCreate

/-! Two-instruction GAS CALL region in a frame that can also create contracts.
    Decoding, memory, forwarding and the rollback checkpoint are shared with
    the ordinary call interpreter. No success or return-data assumption. -/
namespace FormalEVM.World.Execution.AbiCall
open Calls
set_option maxHeartbeats 400000

private theorem localStep {p : Process} (op : opcode p ≠ 0xf0) :
    LocalCreate.step p = step p := by
  rw [LocalCreate.step,ite_eq_right]
  intro bad
  apply op
  rw [opcode,bad]
  rfl

variable {p : Process} {target : Address} {args : Bytes} {rest : List Nat} {off out : Nat}

theorem Site.drive (h : Site p target args rest off out) (j : State) (n : Nat) :
    LocalCreate.drive j (n+2) p =
      if p.env.gas < fee p target then some ⟨j,.exception,0,p.observations⟩
      else if p.journal.depth+1 > 1024 then LocalCreate.drive j n (declined p target rest)
      else (run (entry p target) (child p target args)).bind
        (fun a => LocalCreate.drive j n (resume (ticket p target args rest off out) a)) := by
  rw [LocalCreate.drive,localStep (by rw [h.op]; decide)]
  by_cases low : p.env.gas < 2
  · have unpaid : p.env.gas < fee p target := by
      unfold fee StaticRead.fee Balance.fee
      omega
    rw [step_gas h.op,advance,ite_eq_left (.inl low),ite_eq_left unpaid]
    rfl
  have tag : Execution.opcode (atCall p) = 0xf1 := by
    change ((image p)[p.cpu.pc+1]?.getD 0).toNat = 0xf1
    rw [h.call]
    rfl
  rw [h.reach (by omega)]
  change LocalCreate.drive j (n+1) (atCall p) = _
  rw [LocalCreate.drive,localStep (by rw [tag]; decide),h.opcode]
  by_cases unpaid : p.env.gas < fee p target
  · rw [ite_eq_left unpaid,ite_eq_left unpaid]; rfl
  rw [ite_eq_right unpaid,ite_eq_right unpaid]
  by_cases deep : p.journal.depth + 1 > 1024
  · rw [ite_eq_left deep,ite_eq_left deep]
  rw [ite_eq_right deep,ite_eq_right deep]
  have journal : (ticket p target args rest off out).entry = entry p target := by
    simpa only [Ticket.entry,ticket,request,Message.transfer] using
      (ticket_entry (off := off) p target args rest)
  simp only [journal]
  rfl

end FormalEVM.World.Execution.AbiCall

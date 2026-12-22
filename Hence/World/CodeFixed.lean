import Hence.World.CodeLocal
import Hence.World.ExecutionStorage

/-! Fixed input, arbitrary gas. A bounded pure path suffices even when
    another branch calls into the network. No storage or other account
    is inspected. Guard memory allocations before taking each step. -/

namespace Hence.EVM

private def smallMemory (op : Nat) (stack : List Nat) : Bool :=
  match op,stack with
  | 0x39,off::_::size::_ | 0xf3,off::size::_ | 0xfd,off::size::_ => off + size ≤ 4096
  | 0x51,off::_ | 0x52,off::_ => off + 32 ≤ 4096
  | _,_ => true

/-- Keep all metering and terminal checks in the existing replay rule.
    This filter only bounds the search and its memory use. -/
private def bounded (code : Bytes) (i : Input) : Nat → Frame → Bool
  | 0,_ => false
  | n+1,f =>
    smallMemory (code[f.pc]?.getD 0).toNat f.stack &&
      match step code i f with
      | .next _ g => bounded code i n g
      | .halt .. => true
      | _ => false

def fixedBill (code : Bytes) (i : Input) : Option Bill :=
  if bounded code i 64 {} then replay code i 64 0 {} else none

theorem fixedBill_sound {code : Bytes} {i : Input} {b : Bill}
    (ok : fixedBill code i = some b) (gas : Nat) :
    run code i gas = b.settle gas := by
  unfold fixedBill at ok
  split at ok
  · exact verified ok gas
  · contradiction

end Hence.EVM

namespace Hence.World.Execution.Coverage
open Calls

/-- A successful bill computes the exact child outcome, including low gas.
    A failed search makes no claim about support. -/
theorem fixedReceipt {j : State} {f : Frame} {code : Bytes} {b : EVM.Bill}
    (cert : EVM.fixedBill code (Pure.input f) = some b)
    (installed : j.ledger.code f.codeAt = code) (native : precompile f.codeAt = false) :
    run j f = some (Pure.expected b j f.gas) := by
  have bill := EVM.fixedBill_sound cert f.gas
  have supported : EVM.run code (Pure.input f) f.gas ≠ .unsupported := by
    rw [bill,EVM.Bill.settle]
    split <;> simp
  refine (of_storage native (out := (EVM.run code (Pure.input f) f.gas,project j f.owner)) ?_ ?_).1
  · unfold localRun
    rw [installed,EVM.Storage.run_ofPure supported]
  · simp only [observe,patch_project,bill,Pure.observe_settle]

def staticInput (code data : Bytes) := localOnly code || (EVM.fixedBill code ⟨data,0⟩).isSome

theorem staticInput_total {j : State} {f : Frame} {code data : Bytes}
    (cert : staticInput code data = true) (input : Pure.input f = ⟨data,0⟩)
    (installed : j.ledger.code f.codeAt = code) (native : precompile f.codeAt = false) :
    ∃ a, run j f = some a := by
  rcases Bool.or_eq_true_iff.mp cert with leaf | path
  · exact local_total leaf installed native
  obtain ⟨b,bill⟩ := Option.isSome_iff_exists.mp path
  rw [← input] at bill
  exact ⟨_,fixedReceipt bill installed native⟩

end Hence.World.Execution.Coverage

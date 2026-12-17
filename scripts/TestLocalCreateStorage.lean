import FormalEVM.World.LocalCreatePath

/-! Runtime controls for storage paths before and after CREATE. Keep storage
    ownership distinct from the address supplying the executing code. -/
namespace TestLocalCreateStorage
open FormalEVM World World.Execution

private def owner : Address := 101
private def host : Address := 102
private def child := EVM.Create.address owner 1

private def initial (code : Bytes) (warm : Bool) : State :=
  let old := fun (a : Address) (k : Nat) => if a == owner && k == 0 then 19 else 0
  {ledger := {
    state := {current := old, original := old, refund := 31}
    nonce := fun a => if a == owner then 1 else 0
    code := fun a => if a == host then code else []}
   warmSlot := fun a k => a == owner && (k == 1 || (k == 0 && warm))}

private def check (code : Bytes) (gas : Nat) (exit : Exit) (left : Nat)
    (warm : Bool := false) (static : Bool := false)
    (created : Bool := false) (cleared : Bool := false) : Bool :=
  let f : Frame := ⟨owner,host,100,0,[],gas,static⟩
  match LocalCreate.run (initial code warm) f with
  | none => false
  | some out =>
    let j := out.pending
    let a := j.ledger.state
    out.exit == exit && out.gasLeft == left && out.observed.isEmpty &&
    a.original owner 0 == 19 && a.current owner 0 == (if cleared then 0 else 19) &&
    a.refund == (if cleared then 31 + 4800 else 31) &&
    j.warmSlot owner 0 == (warm || exit.success) && j.warmSlot owner 1 &&
    !j.warmSlot host 0 && a.current host 0 == 0 &&
    j.ledger.nonce owner == (if created then 2 else 1) &&
    j.warm child == created && j.ledger.nonce child == (if created then 1 else 0)

-- SLOAD, MSTORE, RETURN. Observe warm-slot rollback even at the final opcode.
private def readWord : Bytes := [0x5f,0x54,0x5f,0x52,0x60,32,0x5f,0xf3]
#guard check readWord 2115 (.returned (EVM.write 32 19)) 0
#guard check readWord 2114 .exception 0
#guard check readWord 116 (.returned (EVM.write 32 19)) 1 true true
#guard check readWord 114 .exception 0 true true

-- Clear a nonzero slot. RETURN itself requires three gas for memory expansion.
private def clear : Bytes := [0x5f,0x5f,0x55]
private def zeroWord : Bytes := [0x60,32,0x5f,0xf3]
#guard check (clear ++ zeroWord) 5011 .exception 0
#guard check (clear ++ zeroWord) 5012 (.returned (EVM.write 32 0)) 0 (cleared := true)
#guard check (clear ++ zeroWord) 2912 (.returned (EVM.write 32 0)) 0 true (cleared := true)
#guard check (clear ++ zeroWord) 6000 .exception 0 false true
#guard check (clear ++ [0x5f,0x5f,0xfd]) 5020 (.reverted []) 12

-- SLOAD followed by an unchanged SSTORE. The latter costs 100 but needs 2301.
private def unchanged : Bytes := [0x5f,0x54,0x5f,0x55,0x00]
#guard check unchanged 4404 .exception 0
#guard check unchanged 2404 .exception 0 true
#guard check unchanged 2405 (.returned []) 2201 true
#guard check unchanged 4405 (.returned []) 2201

-- Zero-length constructor, followed by a storage path. An exception or
-- REVERT in the suffix must also undo the successful CREATE.
private def make : Bytes := [0x5f,0x5f,0x5f,0xf0]
#guard check (make ++ clear ++ zeroWord) 37018 (.returned (EVM.write 32 0)) 0 (created := true) (cleared := true)
#guard check (make ++ clear ++ zeroWord) 37017 .exception 0
#guard check (make ++ clear ++ [0x5f,0x5f,0xfd]) 37020 (.reverted []) 6
#guard check (clear ++ make ++ [0x00]) 37010 (.returned []) 0 (created := true) (cleared := true)
#guard check (clear ++ make ++ [0x00]) 37009 .exception 0

end TestLocalCreateStorage

import FormalEVM.IR.Auto.GuardSlot

namespace TestGuardSlot
open FormalEVM World World.Execution IR.Auto.GuardSlot

private def load : Bytes := [0x60,7,0x80,0x54]
private def deny : Bytes := [0x5b,0x5f,0x5f,0xfd]
private def reply : Bytes := [0x5f,0x52,0x60,32,0x5f,0xf3]
private def small : Bytes := load ++ [0x60,13,0x57] ++ reply ++ deny
private def wide : Bytes :=
  load ++ [0x61,1,0,0x57] ++ reply ++ List.replicate 242 0 ++ deny

#guard check small 3 && destination small 3 == 13 && after small 3 == 7
#guard check wide 3 && destination wide 3 == 256 && after wide 3 == 8
-- A syntactically correct arm inside PUSH4's payload is not a destination.
#guard !check (load ++ [0x60,8,0x57,0x63] ++ deny) 3
#guard !check (small.set 3 0x55) 3
#guard !check (small.set 4 0x5f) 3
#guard !check (small.set 5 14) 3
#guard !check (small.set 6 0x56) 3
#guard !check (small.set 16 0xf3) 3
#guard !check (wide.set 5 0) 3

private def owner : Address := 101
private def host : Address := 102

-- Execute with distinct code and storage addresses. The original value is
-- deliberately different from the current value read by the guard.
private def agrees (code : Bytes) (warm : Bool) (value gas : Nat) (exit : Exit) (left : Nat) : Bool :=
  let j : State := {
    ledger := {
      state := {
        original := fun _ _ => 17
        current := fun a k => if a == owner && k == 7 then value else 9 }
      code := fun a => if a == host then code else [] }
    warmSlot := fun a k => a == owner && (k == 8 || (k == 7 && warm)) }
  let f : Frame := ⟨owner,host,100,0,[],gas,false⟩
  match LocalCreate.run j f with
  | none => false
  | some o =>
    o.exit == exit && o.gasLeft == left && o.observed.isEmpty &&
    o.pending.warmSlot owner 7 == (warm || exit.success) &&
    o.pending.warmSlot owner 8 && !o.pending.warmSlot host 7 &&
    o.pending.ledger.state.current owner 7 == value &&
    o.pending.ledger.state.current host 7 == 9

private def bare : Bytes := load ++ [0x60,8,0x57,0x00] ++ deny
#guard check bare 3
#guard agrees bare false 0 2118 .exception 0
#guard agrees bare false 0 2119 (.returned []) 0
#guard agrees bare true 0 118 .exception 0
#guard agrees bare true 0 119 (.returned []) 0

-- PUSH1 7; DUP1 cost 6. The vacant suffix returns the remaining key for 13.
private def boundaries (code : Bytes) (warm : Bool) : Bool :=
  let paid := if warm then 119 else 2119
  agrees code warm 1 (paid-1) .exception 0 &&
  agrees code warm 1 (paid+4) .exception 0 &&
  agrees code warm 1 (paid+5) (.reverted []) 0 &&
  agrees code warm (2^256-1) (paid+9) (.reverted []) 4 &&
  agrees code warm 0 (paid-1) .exception 0 &&
  agrees code warm 0 (paid+12) .exception 0 &&
  agrees code warm 0 (paid+13) (.returned (EVM.write 32 7)) 0 &&
  agrees code warm 0 (paid+14) (.returned (EVM.write 32 7)) 1

#guard boundaries small false
#guard boundaries small true
#guard boundaries wide false
#guard boundaries wide true

end TestGuardSlot

import FormalEVM.IR.Auto.CreateRefusal

namespace TestCreateRefusal
open FormalEVM World World.Execution IR.Auto

private def factory : Bytes :=
  [0xf0,0x80,0x15,0x60,13,0x57,0x80,0x3b,0x15,0x60,13,0x57,0,0x5b,0x5f,0x5f,0xfd]

private def entry : State := {ledger := {state := {},nonce := fun _ => 7}}

private def process (gas : Nat) (depth := 1023) (nonce := 1)
    (static := false) (occupied := 0) (code : Bytes := []) (boot : Bytes := [0xfe]) : Process :=
  let f : Frame := ⟨100,100,101,0,[],gas,static⟩
  { env := f, cpu := ⟨0,[0,0,boot.length,9],boot⟩
    observations := [⟨.staticCall,f,.returned [],0⟩]
    journal := {depth, ledger := {
      state := {}
      nonce := fun x => if x == f.owner then nonce else occupied
      code := fun x => if x == f.owner then factory else code }} }

private def check (p : Process) (exit : Exit) (left : Nat) : Bool :=
  let expected := fun (o : Outcome) =>
    o.exit == exit && o.gasLeft == left && o.observed == p.observations &&
    o.pending.ledger.nonce p.env.owner == 7 && !o.pending.warm (CreateBoot.destination p)
  !CreateBoot.admissible p &&
  (LocalCreate.drive entry (p.env.gas + 1) p).any expected &&
  (CreateRefusal.receipt entry p p.cpu.memory).any expected

#guard CheckCreated.check factory 1
#guard !CheckCreated.check (factory.set 4 12) 1
#guard !CheckCreated.check (factory.set 16 0xf3) 1
#guard CreateBoot.admissible (process 50000)
#guard check (process 50000 (static := true)) .exception 0
#guard check (process 32001 1024) .exception 0
#guard check (process 32002 1024) .exception 0
#guard check (process (32002 + 23) 1024) .exception 0
#guard check (process (32002 + 24) 1024) (.reverted []) 0
#guard check (process (32002 + 89) 1024) (.reverted []) 65
#guard check (process (32002 + 89) 1023 (2^64-1)) (.reverted []) 65
-- Depth and nonce are checked before a possible collision.
#guard check (process (32002 + 89) 1024 (occupied := 1)) (.reverted []) 65
#guard check (process (32002 + 24*64-1) (occupied := 1)) .exception 0
#guard check (process (32002 + 24*64) (occupied := 1)) (.reverted []) 0
#guard check (process (32002 + 26*64+63) (code := [0])) (.reverted []) 2
#guard check (process 60000 1024 (boot := List.replicate 49153 0)) .exception 0

end TestCreateRefusal

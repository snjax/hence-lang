import FormalEVM.IR.Auto.WriteWord

namespace TestWriteWord
open FormalEVM World World.Execution IR.Auto

private def compact : Bytes := [0x80,0x91,0x55,0x5f,0x52,0x60,32,0x5f,0xf3]
private def shared : Bytes := [0x80,0x91,0x55,0x5b] ++ compact.drop 3

#check WriteWord.drive (code := compact) (pc := 0) (by decide)
#guard WriteWord.checked ([0x60,0xef] ++ shared) 2
#guard !WriteWord.checked (compact.set 0 0x81) 0
#guard !WriteWord.checked (compact.set 1 0x90) 0
#guard !WriteWord.checked (compact.set 2 0x54) 0
#guard !WriteWord.checked (shared.set 3 0x5c) 0
#guard !WriteWord.checked (compact.set 4 0x53) 0
#guard !WriteWord.checked (compact.set 6 31) 0
#guard !WriteWord.checked (compact.set 8 0xfd) 0
#guard !WriteWord.checked shared.dropLast 0

-- Compare the actual continuation and its certified summary with an independent
-- budget. The setup call is visible even when its log and nonce roll back.
private def exercise (code : Bytes) (warm ro : Bool) (original current addr gas : Nat)
    (success : Bool) (used : Nat) (refund : Int := 0) : Bool :=
  let owner : Address := 12
  let key := 89
  let entry : State := {ledger := {
    state := {original := fun _ _ => original, current := fun _ _ => original}
    code := fun a => if a == owner then code else []}}
  let state : Accounts := {entry.ledger.state with
    current := fun a k => if a == owner && k == key then current else original
    logs := [⟨owner.val,[42],[1,2,3]⟩]}
  let j : State := {entry with
    ledger := {entry.ledger with state,nonce := fun _ => 1}
    warmSlot := fun _ _ => warm}
  let obs : Observation := ⟨.call 0,⟨77,77,owner,0,[],24,false⟩,.returned [],3⟩
  let p : Process := {
    env := ⟨owner,owner,33,0,[],gas,ro⟩
    cpu := ⟨0,[addr,key],List.replicate 75 0xaa⟩
    journal := j
    observations := [obs]}
  let query := fun (o : Outcome) =>
    o.exit == (if success then .returned (EVM.write 32 addr) else .exception) &&
    o.gasLeft == (if success then gas - used else 0) && o.observed == [obs] &&
    o.pending.ledger.state.current owner key == (if success then addr else original) &&
    o.pending.ledger.state.current owner (key+1) == original &&
    o.pending.ledger.nonce owner == (if success then 1 else 0) &&
    o.pending.ledger.state.logs == (if success then state.logs else []) &&
    o.pending.ledger.state.refund == refund && o.pending.warmSlot owner key == success
  match LocalCreate.drive entry (gas+1) p with
  | some out =>
    WriteWord.checked code 0 &&
    WriteWord.fee code 0 (context j p.env) (project j owner) key addr == used &&
    query out && query (WriteWord.result code 0 entry p key addr)
  | none => false

-- The shared JUMPDEST costs one gas. Successful SSTORE alone is insufficient.
#guard exercise compact true false 0 0 77 20006 false 20016
#guard exercise compact true false 0 0 77 20015 false 20016
#guard exercise compact true false 0 0 77 20016 true 20016
#guard exercise shared true false 0 0 77 20016 false 20017
#guard exercise shared true false 0 0 77 20017 true 20017
#guard exercise compact false false 0 0 77 22116 true 22116
#guard exercise shared false false 0 0 77 22116 false 22117
#guard exercise shared false false 0 0 77 22117 true 22117
#guard exercise compact true true 0 0 77 50000 false 20016
#guard exercise shared true false 7 7 0 2917 true 2917 4800

-- Dirty and unchanged slots still require 2301 gas at the SSTORE itself.
#guard exercise compact true false 7 11 7 2306 false 116
#guard exercise compact true false 7 11 7 2307 true 116 2800
#guard exercise compact false false 7 7 7 2306 false 2216
#guard exercise compact false false 7 7 7 2307 true 2216

end TestWriteWord

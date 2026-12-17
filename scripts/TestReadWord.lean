import FormalEVM.IR.Auto.ReadWord

namespace TestReadWord
open FormalEVM World World.Execution IR.Auto

private def word : Bytes := [0x5f,0x52,0x60,32,0x5f,0xf3]
private def direct : Bytes := [0x5f,0x54] ++ word
private def compact : Bytes := [0x5f,0x54,0x5f,0x52,0x59,0x5f,0xf3]
private def shared : Bytes := [0x5f,0x54,0x60,5,0x56,0x5b] ++ word
private def far : Bytes := [0x5f,0x54,0x61,1,0,0x56] ++ List.replicate 250 0 ++ [0x5b] ++ word

-- Any certified pure prefix can be used, without an admission or funding premise.
example {j : State} {f : Frame}
    (image : j.ledger.code f.codeAt = shared) (native : Calls.precompile f.codeAt = false) :
    LocalCreate.run j f = some (ReadWord.result j f 0 27) :=
  ReadWord.run (pc := 1) (key := 0) (cost := 2)
    (.cons (g := 2) rfl (by decide) (.refl _)) (by decide) image native

-- Owner and code addresses differ. Read the current value at the owner,
-- and roll back even the warm slot update on an OOG after the load.
private def exercise (code : Bytes) (post : Nat) : Bool :=
  ReadWord.checked code 1 && ReadWord.fee code 1 == post && [true,false].all fun warm =>
    let j : State := {
      ledger := {
        state := {current := fun a k => if a == 12 && k == 0 then 73 else 22, refund := 17}
        code := fun a => if a == 14 then code else []}
      warmSlot := fun a k => a == 12 && k == 0 && warm}
    let cost := 2 + (if warm then 100 else 2100) + post
    [0, cost - 1, cost, cost + 7].all fun gas =>
      let f : Frame := ⟨12,14,19,0,[],gas,true⟩
      let ok := gas ≥ cost
      let expected := ReadWord.result j f 0 (2 + post)
      match LocalCreate.run j f with
      | none => false
      | some out =>
        out.exit == (if ok then .returned (EVM.write 32 73) else .exception) &&
        out.gasLeft == gas - cost && out.observed.isEmpty && out.pending.ledger.state.refund == 17 &&
        out.pending.warmSlot 12 0 == (warm || decide ok) && !out.pending.warmSlot 14 0 &&
        !out.pending.warmSlot 12 1 && out.exit == expected.exit && out.gasLeft == expected.gasLeft

#guard exercise direct 13
#guard exercise compact 12
#guard exercise shared 25
#guard exercise far 25
#guard !ReadWord.checked (direct.set 1 0x55) 1
#guard !ReadWord.checked (direct.set 5 31) 1
#guard !ReadWord.checked (compact.set 4 0x36) 1
#guard !ReadWord.checked (compact.set 6 0xfd) 1
#guard !ReadWord.checked (shared.set 4 0x57) 1
-- The apparent destination at 6 is a byte inside PUSH1.
#guard !ReadWord.checked ([0x5f,0x54,0x60,6,0x56,0x60,0x5b] ++ word) 1

end TestReadWord

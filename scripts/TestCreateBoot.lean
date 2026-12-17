import FormalEVM.IR.Auto.CreateBoot
import FormalEVM.Market.Boot

namespace TestCreateBoot
open FormalEVM World World.Execution IR.Auto.CreateBoot Proof.Inventory

-- Reuse an existing deployment certificate directly, with no contract-specific
-- hypotheses about gas, constructor behaviour or EIP-150.
#check create (initcode := Market.init) (rt := Market.code) Market.image
#guard need Market.code == 638654

private def tiny : Bytes :=
  [0x34,0x15,0x60,8,0x57,0x5f,0x5f,0xfd,0x5b,0x60,1,0x80,0x60,18,0x5f,0x39,0x5f,0xf3,0]

#guard Boot.checked emptyPlan noSlot tiny [0]
#guard !Boot.checked emptyPlan noSlot tiny [1]
#guard !Boot.checked emptyPlan noSlot (tiny.set 13 19) [0]
#guard !Boot.checked emptyPlan noSlot (tiny.set 18 0xef) [0xef]
#guard need [0] == 241

private def input (gas : Nat) : Process :=
  {env := ⟨12,12,13,0,[],gas,false⟩
   journal := {ledger := {state := {}, code := fun a => if a == 12 then [0xf0] else []}}
   cpu := {memory := 99 :: tiny, stack := [0,1,tiny.length,44]}
   returnData := [0xab]}

#guard admissible (input 0)
#guard !admissible {input 0 with env := {(input 0).env with readOnly := true}}
#guard !admissible {input 0 with journal := {(input 0).journal with depth := 1024}}

example (gas : Nat) (ready : Ready (input gas)) :
    LocalCreate.step (input gas) = result (input gas) 1 [44] tiny [0] :=
  step (by decide) ready rfl rfl rfl

private def check (gas : Nat) (success : Bool) (left : Nat) : Bool :=
  let p := input gas
  let a := destination p
  match result p 1 [44] tiny [0] with
  | .next q =>
    q.cpu.stack == [if success then a.val else 0,44] && q.cpu.pc == 1 &&
    q.returnData == [] && q.env.gas == left && q.journal.warm a &&
    q.journal.ledger.nonce 12 == 1 && q.journal.ledger.nonce a == (if success then 1 else 0) &&
    q.journal.ledger.code a == (if success then [0] else [])
  | _ => false

-- 32002 gas for CREATE and initcode metering. For a child cost of 241,
-- 243 gas in the parent is one short due to EIP-150.
#guard match result (input 32001) 1 [44] tiny [0] with
  | .halt .exception 0 => true
  | _ => false
#guard check (32002 + 10) false 0
#guard check (32002 + 243) false 3
#guard check (32002 + 244) true 3
#guard check (32002 + 900) true 659

end TestCreateBoot

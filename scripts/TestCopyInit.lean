import FormalEVM.IR.Auto.CopyInit

namespace TestCopyInit
open FormalEVM World World.Execution IR.Auto

private def boot : Bytes :=
  [0x34,0x15,0x60,8,0x57,0x5f,0x5f,0xfd,0x5b,0x60,1,0x80,0x60,18,0x5f,0x39,0x5f,0xf3,0]
private def parent : Bytes :=
  [0x60,44, 0x60,19,0x80,0x60,21,0x5f,0x39,0x5f,0x5f,0xf0,
   0x5f,0x52,0x60,32,0x52,0x60,64,0x5f,0xf3] ++ boot

#guard CopyInit.checked parent 2 boot && CopyInit.source parent 2 == 21
#guard CopyInit.after parent 2 == 11 && CopyInit.fee boot == 24

-- The generic continuation retains the key, even with a dynamic input.
#check CopyInit.path (code := parent) (pc := 2) (boot := boot) (by decide)
example {p : Process} (img : image p = parent) (cpu : p.cpu = ⟨11,[0,0,19,44],boot⟩)
    (ready : CreateBoot.Ready p) :
    LocalCreate.step p = CreateBoot.result p 0 [44] boot [0] :=
  CopyInit.step (pc := 2) (by decide) (by decide) img cpu ready

-- The whole template must be present, even if the missing byte would be
-- padded with a zero by CODECOPY. Also reject altered data or control flow.
#guard !CopyInit.checked parent.dropLast 2 boot
#guard !CopyInit.checked (parent.set 24 9) 2 boot
#guard !CopyInit.checked (parent.set 3 18) 2 boot
#guard !CopyInit.checked (parent.set 4 0x81) 2 boot
#guard !CopyInit.checked (parent.set 6 20) 2 boot
#guard !CopyInit.checked (parent.set 8 0x37) 2 boot
#guard !CopyInit.checked (parent.set 10 0x34) 2 boot
#guard !CopyInit.checked (parent.set 11 0xf5) 2 boot

-- Independent PUSH widths. 32 words exercise the quadratic memory term.
private def big : Bytes := List.replicate 1024 0xa5
private def span (dst : Bytes) (n : Nat) (data : Bytes) : Bytes :=
  let size := if data.length < 256 then [0x60,19] else [0x61,4,0]
  let ops := size ++ [0x80] ++ dst ++ [0x5f,0x39,0x5f,0x5f,0xf0]
  ops ++ List.replicate (n - ops.length) 0 ++ data ++ [0xf3]
#guard CopyInit.checked (span [0x61,1,0] 256 boot) 0 boot
#guard CopyInit.checked (span [0x60,11] 11 big) 0 big
#guard CopyInit.checked (span [0x61,1,0] 256 big) 0 big
#guard CopyInit.fee big == 212

-- PUSH1 key 3, copy prefix 24, CREATE 32002, boot and code deposit 241,
-- then 19 to return both the installed address and the key.
private def exercise (gas : Nat) (success : Bool) : Bool :=
  let addr := EVM.Create.address 12 0
  let j : State := {ledger := {state := {}, code := fun a => if a == 12 then parent else []}}
  match LocalCreate.run j ⟨12,12,33,0,[],gas,false⟩ with
  | none => false
  | some out =>
    out.gasLeft == gas - 32289 && out.observed.isEmpty &&
    out.exit == (if success then .returned (EVM.write 32 addr.val ++ EVM.write 32 44)
                 else .exception) &&
    out.pending.ledger.code addr == (if success then [0] else []) &&
    out.pending.warm addr == success && out.pending.ledger.nonce 12 == (if success then 1 else 0)

#guard [0,21,26,27,32028,32288].all (exercise · false)
#guard [32289,32345].all (exercise · true)

end TestCopyInit

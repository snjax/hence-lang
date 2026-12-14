import FormalEVM.Flash.GrantCode
import FormalEVM.Examples.Binary
import FormalEVM.IR

open FormalEVM FormalEVM.Examples

def hex (bs : EVM.Bytes) : String :=
  String.join (bs.map fun b => (if b.toNat < 16 then "0" else "") ++
    String.ofList (Nat.toDigits 16 b.toNat))

def main : IO Unit := do
  IO.FS.createDirAll ".work"
  IO.FS.writeFile ".work/flash_grant.creation.hex" (hex Flash.Grant.init ++ "\n")
  IO.FS.writeFile ".work/flash_grant.runtime.hex" (hex Flash.Client.code ++ "\n")
  for (contract,sig) in [(Examples.Add,0x771602f7),(Examples.Sub,0xb67d77c5),(Examples.Mul,0xc8a4ac9c),(Examples.Div,0xa391c15b)] do
    let some b := IR.compile contract sig | throw (IO.userError s!"Cannot lower {contract.name}")
    let base := ".work/" ++ contract.name.toLower
    IO.FS.writeFile (base ++ ".runtime.hex") (hex b.code ++ "\n")
    IO.FS.writeFile (base ++ ".creation.hex") (hex b.creation ++ "\n")
    IO.println s!"{contract.name}  {b.creation.length} init  {b.code.length} runtime"

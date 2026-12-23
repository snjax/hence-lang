import Hence.World.LocalCreate
import Lean.Data.Json

/-! Runs frames in the EVM model of the certificates, one JSON object per line. See test_model.py. -/
open Lean Hence Hence.World Hence.World.Calls Hence.World.Execution

def nat (j : Json) : Except String Nat := do
  let s ← j.getStr?
  match s.toNat? with | some n => pure n | none => throw s!"not a number: {s}"

def field (j : Json) (k : String) : Except String Json := j.getObjVal? k
def num (j : Json) (k : String) : Except String Nat := do nat (← field j k)

def hexDigit (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87

def bytes (j : Json) (k : String) : Except String EVM.Bytes := do
  let rec go : List Char → EVM.Bytes
    | a :: b :: cs => UInt8.ofNat (16 * hexDigit a + hexDigit b) :: go cs
    | _ => []
  return go (← (← field j k).getStr?).toList

def hex (bs : EVM.Bytes) : String :=
  String.ofList (bs.flatMap fun b => [b.toNat / 16, b.toNat % 16].map fun d => (Nat.digitChar d))

def addr (n : Nat) : Address := Fin.ofNat _ n

structure Start where
  address : Nat
  balance : Nat
  nonce : Nat
  code : EVM.Bytes
  storage : List (Nat × Nat)

def Start.read (j : Json) : Except String Start := do
  let cells ← (← (← field j "storage").getArr?).toList.mapM fun c => do
    return (← nat (← c.getArrVal? 0),← nat (← c.getArrVal? 1))
  return ⟨← num j "address",← num j "balance",← num j "nonce",← bytes j "code",cells⟩

def answer (j : Json) : Except String Json := do
  let xs ← (← (← field j "accounts").getArr?).toList.mapM Start.read
  let at_ (a : Address) := xs.find? (·.address == a.val)
  let cell (a : Address) (k : Nat) : Nat := ((at_ a).bind (·.storage.lookup k)).getD 0
  let warm ← (← (← field j "warm").getArr?).toList.mapM nat
  let to ← num j "to"
  let world : State := {
    ledger := {
      state := {timestamp := Fin.ofNat _ (← num j "time"), original := cell, current := cell}
      balance := fun a => ((at_ a).map (·.balance)).getD 0
      nonce := fun a => ((at_ a).map (·.nonce)).getD 0
      code := fun a => ((at_ a).map (·.code)).getD []}
    warm := fun a => warm.contains a.val}
  let value ← num j "value"
  let sender := addr (← num j "from")
  -- The sender has paid already.
  let world := {world with ledger := world.ledger.transfer sender (addr to) value}
  let frame : World.Frame := ⟨addr to,addr to,sender,value,← bytes j "data",← num j "gas",false⟩
  let some o := LocalCreate.run world frame | return .mkObj [("exit","unsupported")]
  let l := o.pending.ledger
  let (exit,data) := match o.exit with
    | .returned d => ("returned",d)
    | .reverted d => ("reverted",d)
    | _ => ("exception",[])
  let str (n : Nat) := Json.str (toString n)
  let asked ← (← (← field j "keys").getArr?).toList.mapM nat
  return .mkObj [("exit",exit),("data",hex data),("left",str o.gasLeft),
    ("refund",str (l.state.refund.toNat)),
    ("logs",.arr (l.state.logs.map fun e => .mkObj [("address",str e.address),
      ("topics",.arr (e.topics.map str).toArray),("data",hex e.data)]).toArray),
    ("accounts",.arr (xs.map fun x => let a := addr x.address
      .mkObj [("balance",str (l.balance a)),("nonce",str (l.nonce a)),
        ("storage",.arr (asked.map fun k => str (l.state.current a k)).toArray)]).toArray)]

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match Json.parse line >>= answer with
    | .ok j => IO.println j.compress
    | .error e => throw (IO.userError e)
    (← IO.getStdout).flush

import FormalEVM.World.CallProof

namespace FormalEVM.World.Examples.CallChecks

open Calls

set_option maxRecDepth 8000

def host : Address := 256
def delegate : Address := 257
def target : Address := 512

/-- Run CALL from a delegated parent's code, with host as the storage
    and balance owner. A previous return buffer checks that it gets cleared. -/
def site (program : Bytes := []) (value : Nat := 2) (request : Nat := 0)
    (gas : Nat := 50000) (depth : Nat := 0) (warm : Bool := false)
    (ro : Bool := false) (to : Nat := 512) (output : Nat := 0) (mem : Bytes := []) :
    Running Unit Unit :=
  let ledger : Ledger Unit := {
    state := ()
    balance := fun a => if a = host then 5 else 0
    code := fun a => if a = delegate then [0xf1] else if a = target then program else [] }
  { env := ⟨host,delegate,768,0,[],gas,ro⟩
    cpu := ⟨0,[request,to,value,0,0,0,output,77],mem⟩
    journal := {ledger, depth, warm := fun a => a == host || (a == target && warm)}
    returnData := [255] }

inductive Observation where
  | unsupported
  | abort
  | next (gas paid remaining : Nat) (stack : List Nat) (data mem : Bytes)
      (warm : Bool) (depth : Nat)
  deriving DecidableEq, Repr

def observe (p : Running Unit Unit) : Observation :=
  match execute pureBody p with
  | none => .unsupported
  | some .exception => .abort
  | some (.next q) =>
    let l := q.journal.ledger
    .next q.env.gas (l.balance target) (l.balance host) q.cpu.stack q.returnData
      (q.cpu.memory.take 2) (q.journal.warm target) q.journal.depth

/-- A cold empty account, value payment, 25000 charge, unused stipend. -/
theorem paid : observe (site []) = .next 15700 2 3 [1,77] [] [] true 0 := by decide +kernel

/-- Reverting the child restores the balance but keeps the account warm. -/
theorem rolled_back :
    observe (site [0x5f,0x5f,0xfd]) = .next 40696 0 5 [0,77] [] [] true 0 := by decide +kernel

theorem self_payment :
    observe (site [] (to := 256)) = .next 43200 0 5 [1,77] [] [] false 0 := by decide +kernel

theorem insufficient :
    observe (site [] 6) = .next 15700 0 5 [0,77] [] [] true 0 := by decide +kernel

theorem depth :
    observe (site [] (depth := 1024)) = .next 15700 0 5 [0,77] [] [] true 1024 := by decide +kernel

theorem last_depth :
    observe (site [] (depth := 1023)) = .next 15700 2 3 [1,77] [] [] true 1023 := by decide +kernel

theorem static :
    observe (site [] (ro := true)) = .abort := by decide +kernel

theorem unfunded :
    observe (site [] (gas := 36599)) = .abort := by decide +kernel

theorem underflow :
    observe {site [] with cpu := ⟨0,[1,2,3],[]⟩} = .abort := by decide +kernel

theorem native :
    observe (site [] 0 (to := 1)) = .unsupported := by decide +kernel

theorem child_oog :
    observe (site [0x5f,0] 0 1 (warm := true)) =
      .next 49899 0 5 [0,77] [] [] true 0 := by decide +kernel

theorem partial_copy :
    observe (site [0x60,42,0x5f,0x52,0x60,2,0x60,30,0xfd] 0 1000
      (output := 1) (mem := [11,22])) =
      .next 47383 0 5 [0,77] [0,42] [0,22] true 0 := by decide +kernel

/-- Zero-sized regions ignore the offset, and the destination address
    uses only the lower 160 bits. -/
theorem zero_size :
    observe {site [] with cpu := ⟨0,[0,2^160+512,2,2^255,0,2^255,0,77],[]⟩} =
      .next 15700 2 3 [1,77] [] [] true 0 := by decide +kernel

end FormalEVM.World.Examples.CallChecks

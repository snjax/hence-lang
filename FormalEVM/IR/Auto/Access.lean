import FormalEVM.World.Series
import FormalEVM.EVM.Deployment

/-! Reconstruct the entry of a top-level Cancun CALL from the transaction
    inputs. Children inherit the journal. Duplicate keys and addresses affect
    gas on every occurrence but are only members of a single warm set. -/
namespace FormalEVM.IR.Auto.Access
open World World.Execution EVM.Deployment

def valid (xs : AccessList) : Bool :=
  xs.all fun (a,ks) => decide (a < 2^160) && ks.all (· < EVM.modulus)

def intrinsic (data : Bytes) : Nat :=
  data.foldl (fun n b => n + if b == 0 then 4 else 16) 21000

def opening (sender target : Address) (now : Fin EVM.modulus) (xs : AccessList)
    (coinbase : Option Address := none) : Opening := {
  timestamp := now
  warm := fun a => a == sender || a == target || Calls.precompile a ||
    coinbase == some a || xs.any (fun pair => pair.1 == a.val)
  warmSlot := fun a => (initial a.val xs).warm }

/-- Callers must check intrinsic gas before admitting the invocation. -/
def call (sender target : Address) (value : Nat) (data : Bytes) (limit : Nat)
    (now : Fin EVM.modulus) (xs : AccessList) (coinbase : Option Address := none) : Invocation :=
  let cost := intrinsic data + accessFee xs
  ⟨⟨target,target,sender,value,data,limit - cost,false⟩,
    some (opening sender target now xs coinbase)⟩

end FormalEVM.IR.Auto.Access

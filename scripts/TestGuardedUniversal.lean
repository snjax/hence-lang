import FormalEVM.IR.Auto.Batch.GuardedUniversal

/-! Exercise the gated proxy against its bytecode without the deployment CLI.
    Each request starts a fresh transaction. The SSTORE price after the first
    committed activation differs from the cost of a discarded activation. -/
namespace FormalEVM.TestGuardedUniversal
open World World.Execution IR.Auto IR.Auto.Batch.PairProxy IR.Auto.ServiceReplay Proof.Account.Proxy

def host : Address := 0x100
def user : Address := 0x101

-- Each implementation returns its version from the actual delegated frame.
def version (v : UInt8) : Bytes := [0x60,v,0x5f,0x52,0x60,32,0x5f,0xf3]

def initial (d : Config) : State :=
  {ledger := {state := {}, code := fun x =>
    if x = host then d.gatedRuntime else if x = d.first then version 1
    else if x = d.second then version 2 else []}}

def upgrade (sender : Address) (gas : Nat) (keep := true) (warm := false) : Request :=
  {frame := ⟨host,host,sender,0,[0xd5,0x5e,0xc6,0x97],gas,false⟩
   opening := some {warmSlot := fun x k => warm && x == host && k == tag}
   keep}

def probe : Request :=
  {frame := ⟨host,host,user,0,[],50000,false⟩, opening := some {}}

def inputs (d : Config) : List Request :=
  let denied := upgrade d.admin 30000
  [probe, {denied with frame := {denied.frame with readOnly := true}}, upgrade user 30000,
   upgrade d.admin 22282, upgrade d.admin 22283 false,
   probe, upgrade d.admin 20182 true true, upgrade d.admin 20183 true true,
   probe, upgrade d.admin 2483, upgrade d.admin 2484, upgrade user 30000,
   upgrade d.admin 2484 true true, probe]

local instance (xs : List Request) : Decidable (Requests host xs) := by
  unfold Requests Request.free Coverage.Direct
  infer_instance

local instance (d : Config) (qs : List RecordedCall) : Decidable (GatedControlled d qs) := by
  unfold GatedControlled MayUpgrade
  infer_instance

local instance (d : Config) (qs : List RecordedCall) : Decidable (Controlled d qs) := by
  unfold Controlled MayUpgrade
  infer_instance

def check (wide : Bool) : Bool := Id.run do
  let d : Config := ⟨0x102,0x103,0x104,wide⟩
  let some (qs,k) := driveJournal (initial d) (inputs d) | return false
  let admins := qs.filter fun q => EVM.read 4 q.frame.data == selector
  let answer := fun v => Exit.returned (EVM.write 32 v)
  return decide (Requests host (inputs d)) &&
    decide (GatedControlled d qs) && decide (Controlled d (qs.map charge)) &&
    -- The ungated threshold would incorrectly accept the one-gas-short attempts.
    !decide (Controlled d qs) &&
    admins.map (fun q => gatedAdminNeed q.entry q.frame) ==
      [22283,22283,22283,22283,20183,20183,2484,2484,2484,2484] &&
    admins.map (fun q => q.receipt.gasLeft) ==
      [0,29820,0,0,0,0,0,101,29820,2201] &&
    qs.map (fun q => q.receipt.exit) ==
      [answer 1,.exception,.reverted [],.exception,.returned [],answer 1,.exception,.returned [],
       answer 2,.exception,.returned [],.reverted [],.returned [],answer 2] &&
    (qs.flatMap (fun q => q.receipt.observed)).map (fun o => o.frame.codeAt) ==
      [d.first,d.first,d.second,d.second] &&
    -- A successful SSTORE can be observed in pending and still get discarded.
    (qs.filter (fun q => !q.keep)).map (fun q => q.atExit.current tag) == [1] &&
    qs.map (fun q => q.after.current tag) == [0,0,0,0,0,0,0,1,1,1,1,1,1,1] &&
    k.ledger.state.current host tag == 1 &&
    k.ledger.state.current d.first tag == 0 && k.ledger.state.current d.second tag == 0

example : [false,true].all check = true := by native_decide

end FormalEVM.TestGuardedUniversal

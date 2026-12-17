import FormalEVM.IR.Auto.ServiceUnlocked

namespace FormalEVM.TestServiceUnlocked
open World World.Execution IR.Auto.ServiceReplay

private def site (addr : Address) (code : Bytes) : Proof.Bundle.Item where
  target := addr
  init := []
  image := code
  limit := 10000
  paid := 1000

private def lookup : Bytes := [0x5f,0x5c,0x5f,0x52,0x5f,0x5f,0x5d,0x60,32,0x5f,0xf3]
private def write : Bytes := [0x60,1,0x5f,0x5d]
private def delegate : Bytes := List.replicate 4 0x5f ++ [0x60,102,0x5a,0xf4]
private def visit : Bytes := List.replicate 5 0x5f ++ [0x60,101,0x5a,0xf1]
private def caller := delegate ++ visit
private def roots := [site 101 lookup]
private def network := [site 100 caller,site 101 lookup,site 102 write]

private def init (lock : Nat) : State :=
  {ledger := {state := { transient := fun a k => if a = 101 ∧ k = 0 then lock else 0 },
              code := fun a => if a = 100 then caller else if a = 101 then lookup
                else if a = 102 then write else []}}

-- Inspect instructions, not immediate data. CALL and STATICCALL are allowed.
#guard Unlocked.image [0x61,0xf4,0x5d,0xf1,0xfa]
#guard !Unlocked.image [0x61,0xf4,0x5d,0x5d]
#guard Unlocked.image [0x5f,0x5f,0x5d]
#guard Unlocked.image [0x60,0,0x60,1,0x5d]
#guard !Unlocked.image [0x60,1,0x5f,0x5d]
#guard !Unlocked.image [0x5f,0x5b,0x5f,0x5d]
#guard !Unlocked.image [0x5f,0x5f,0x5b,0x5d]
#guard !Unlocked.image [0x5f,0x5c,0x5f,0x5d]
#guard !Unlocked.image [0x5f,0x5f,0xf1,0x5d]
#guard !Unlocked.image ([0x5f,0x7f,0x5d,0x5d,0xf4] ++ List.replicate 29 0 ++ [0x5d,0x5d])
#guard !Unlocked.image delegate
#guard Unlocked.check roots (init 0)
#guard !Unlocked.check roots (init 1)
#guard !Unlocked.check [site 101 lookup,site 102 write] (init 0)

-- The foreign DELEGATECALL must write only in the caller's context.
-- The following sibling and the later direct view see an unlocked provider.
private def call (a : Address) : Request := {frame := ⟨a,a,60,0,[],100000,false⟩}
private def reads : Bool :=
  match driveJournal (init 0) [call 100, call 101] with
  | some ([q,r],k) =>
    q.receipt.exit.success && q.receipt.observed.map (·.exit) ==
      [.returned [],.returned (List.replicate 32 0)] &&
    r.receipt.exit == .returned (List.replicate 32 0) &&
    k.ledger.state.transient 100 0 == 1 && k.ledger.state.transient 101 0 == 0
  | _ => false
#guard reads

-- Reverting and discarding a caller both discard the delegate's write.
private def rollback (discard : Bool) : Bool :=
  let j := init 0
  let revert := caller ++ [0x5f,0x5f,0xfd]
  let s := if discard then j else {j with ledger := {j.ledger with
    code := fun a => if a = 100 then revert else j.ledger.code a}}
  match driveJournal s [{call 100 with keep := !discard},call 101] with
  | some ([q,r],k) =>
    q.receipt.exit.success == discard && q.receipt.observed.length == 2 &&
    r.receipt.exit == .returned (List.replicate 32 0) &&
    k.ledger.state.transient 100 0 == 0 && k.ledger.state.transient 101 0 == 0
  | _ => false
#guard rollback true
#guard rollback false

-- Nothing about the request list, dynamic targets, or success is assumed
-- beyond the base admission condition. The clients need no opcode scan.
example {xs : List Request} (installed : Proof.Bundle.Installed network (init 0))
    (fit : ServiceRoots.Admits network (fun _ _ => True) Coverage.Ordinary (init 0) xs) :
    ServiceRoots.Admits network (fun j f => false = false → ∀ ⦃k g⦄,
      Coverage.Descendant j f k g → g.owner ∈ Proof.Bundle.sites roots → ¬ Gate.locked k g.owner)
      Coverage.Ordinary (init 0) xs :=
  Unlocked.inputs (roots := roots) (guarded := false) installed
    (fun _ m => by simp [roots] at m; simp [network,m]) (by intro; decide) fit

end FormalEVM.TestServiceUnlocked

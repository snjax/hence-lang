import FormalEVM.IR.Auto.ServiceVisits
import FormalEVM.Market.LiveInputs
import FormalEVM.Market.SlotPolicy

namespace FormalEVM.TestServiceVisits
open World World.Execution Proof IR IR.Auto IR.Auto.ServiceReplay IR.Auto.ServiceReplay.ServiceRoots
open Market.Replay DSL.Exchange.Full

-- Root and child inputs both follow from executable checks on the journal.
example {actions boot base total w p} {d : Bundle.Item} {ds items : List Bundle.Item}
    {j k : State} {qs : List RecordedCall} {inputs : List Request}
    {frames : Address → List Frame}
    (h : Checked actions boot d.image base total w)
    (src : DSL.Service.Translation actions imports p) (sep : keysOk (frames d.target) = true)
    (net : ServiceNetwork d ds j Coverage.Ordinary)
    (emptySlots : d.post.current = ({} : EVM.Storage.State).current)
    (roots : checkRoots items (fun u f => admitsFrame (frames f.owner) u f) qs = true)
    (played : driveJournal j inputs = some (qs,k))
    (children : checkChildren d.target w.preservesSlots (admitsFrame (frames d.target)) qs = true)
    (pass : safeVisits d.target w.preservesSlots qs = true) :
    Stable d.target qs :=
  h.stableOfAdmits (index := fun a => scopeOf (frames a)) src (keysOk.sound sep) net emptySlots
    (checkRoots.sound admitsFrame.sound played roots) played
    (checkChildren.sound admitsFrame.sound children) pass

private def pay (owner value : UInt8) : Bytes :=
  [0x5f,0x5f,0x5f,0x5f,0x60,value,0x60,owner,0x5a,0xf1,0x50]
private def readAllowance : Bytes :=
  [0x7f,0xdd,0x62,0xed,0x3e] ++ List.replicate 28 0 ++
  [0x5f,0x52,0x60,7,0x60,4,0x52,0x60,8,0x60,36,0x52,
   0x5f,0x5f,0x60,68,0x5f,0x5f,0x60,100,0x5a,0xf1,0]
private def world (n : Nat) : State :=
  {ledger := {
    state := {}
    balance := fun a => if a = 200 then 30 else if a = 100 then n else 0
    code := fun a =>
      if a = 200 then pay 201 10 ++ [0] else
      if a = 201 then pay 100 3 ++ pay 100 4 ++ [0] else
      if a = 202 then readAllowance else
      if a = 203 then pay 100 0 ++ [0x5f,0x5f,0xfd] else []}}
private def call (owner : Address) (keep : Bool) : Request :=
  {frame := ⟨owner,owner,300,0,[],200000,false⟩, keep, opening := some {}}
private def probe (owner : Address) (n : Nat := 0) (keep := true) :=
  (driveJournal (world n) [call owner keep]).map fun (qs,_) =>
    let allow := fun _ : Frame => true
    let frames := inputFrames 100 allow qs
    (frames.map Frame.value,checkChildren 100 allow (admitsFrame frames) qs,
      checkChildren 100 allow (admitsFrame []) qs,
      checkChildren 100 allow (fun j f => j.ledger.balance f.owner == 3) qs,
      checkChildren 100 allow (fun _ _ => false) qs,keysOk frames)

-- 200 forwards to 201 which pays 3 and then 4 to 100. The second
-- child sees the first credit, so an opening balance of 2^256-4 fails
-- precisely at the second entry.
#guard probe 200 == some ([3,4],true,true,false,false,true)
#guard probe 200 (2^256-4) == some ([3,4],false,false,false,false,true)
#guard (driveJournal (world 0) [call 200 true]).map (fun (qs,_) =>
  checkChildren 100 (fun _ => true) (fun k f =>
    k.ledger.balance f.owner == if f.value = 3 then 3 else 7) qs) == some true

-- Reverted and discarded parents need no entry proof. Direct roots are
-- included in the scope, but checked separately by Admits.
#guard probe 203 == some ([],true,true,true,true,true)
#guard probe 200 0 false == some ([],true,true,true,true,true)
#guard probe 100 == some ([0],true,true,true,true,true)

-- allowance(7,8) is covered by the collected frames and rejected with an
-- empty footprint. Check a swapped key as a negative control.
#guard probe 202 == some ([0],true,false,false,false,true)
#guard (driveJournal (world 0) [call 202 true]).map (fun (qs,_) =>
  let fs := inputFrames 100 (fun _ => true) qs
  (decide (scopeOf fs 7 8),decide (scopeOf fs 8 7))) == some (true,false)

private def item (a : Address) : Bundle.Item :=
  {target := a, init := [], image := [], limit := 0, paid := 0}

-- The root checker observes the real balances after earlier settlements.
-- A discarded predecessor cannot fund a later root. Reverted and discarded
-- direct roots still require admission.
private def roots (xs : List Request) :=
  (driveJournal (world 0) xs).map fun (qs,_) =>
    (checkRoots [item 200,item 100] (fun _ _ => true) qs,
     checkRoots [item 200,item 100] (fun k f => f.owner != 100 || k.ledger.balance 100 == 7) qs,
     checkRoots [item 200] (fun _ _ => true) qs)

#guard roots [call 200 true,call 100 true] == some (true,true,false)
#guard roots [call 200 false,call 100 true] == some (true,false,false)
#guard roots [call 203 true] == some (false,false,false)
#guard roots [call 100 false] == some (true,false,false)
-- A call using another account's code cannot be accepted as a direct root.
#guard roots [{frame := ⟨100,200,300,0,[],200000,false⟩}] == some (false,false,false)

end FormalEVM.TestServiceVisits

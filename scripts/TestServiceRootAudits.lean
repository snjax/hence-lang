import FormalEVM.Market.RootPolicy
import FormalEVM.IR.Auto.ServiceVisits

namespace FormalEVM.TestServiceRootAudits
open World World.Execution Proof IR.Auto IR.Auto.ServiceReplay IR.Auto.ServiceReplay.ServiceRoots
open Market.Replay DSL.Exchange.Full

-- An arbitrary generated plan. Neither a source model nor a domain check
-- is required for the peers. Keep the exact candidate's permission table.
example {lp exchange actions raw boot body base total w} {roots plan : List Bundle.Item}
    {j : State} {check : Domain}
    (h : Checked raw boot body base total w) (sources : Sources lp exchange actions raw)
    (shared : Histories plan plan j check) (subset : roots ⊆ plan)
    (linked : ∀ d ∈ roots, ServiceNetwork d plan j check)
    (images : ∀ d ∈ roots, d.image = body ∧ d.post = EVM.Deployment.initial d.target.val d.access) :
    (networkSpec lp exchange actions boot body base total).RootAuditsWith
      w.preservesSlots roots plan j check :=
  h.rootAuditsWith sources
    (Interface.rootAudits _ shared subset fun d mem =>
      (h.deliver sources).networkRule d (images d mem).1 (images d mem).2)
    linked images

example {roots plan : List Bundle.Item} {j k : State} {qs : List RecordedCall}
    {xs : List Request} {frames : Address → List Frame}
    (played : driveJournal j xs = some (qs,k))
    (pass : checkRoots plan (fun u f =>
      !(Bundle.sites roots).contains f.owner || admitsFrame (frames f.owner) u f) qs = true) :
    Admits plan (allowedRoots roots (fun u f => Inputs (scopeOf (frames f.owner)) u f))
      Coverage.Ordinary j xs :=
  checkRoots.sound (allowedRoots.sound admitsFrame.sound) played pass

private def increment : Bytes := [0x5f,0x54,0x60,1,0x01,0x5f,0x55,0]
private def callback : Bytes := [0x5f,0x5f,0x5f,0x5f,0x5f,0x60,100,0x5a,0xf1,0]
private def code (a : Address) : Bytes :=
  if a = 100 then increment else if a = 200 then [0x60,7,0x5f,0x55,0] else
  if a = 201 then [0x60,9,0x5f,0x55,0] else if a = 202 then [0x5f,0x54,0] else
  if a = 203 then callback else []
private def world : State := {ledger := {state := {},code}}
private def item (target : Address) : Bundle.Item :=
  {target, init := [],image := code target,limit := 0,paid := 0}
private def call (owner : Address) (data : Bytes := []) (keep := true) : Request :=
  {frame := ⟨owner,owner,300,0,data,100000,false⟩, keep, opening := some {}}
private def probe (xs : List Request) :=
  let roots := [item 100]
  let plan := roots ++ [item 200,item 201,item 202,item 203]
  (driveJournal world xs).map fun (qs,k) =>
    (checkRoots plan (fun _ f => !(Bundle.sites roots).contains f.owner || f.data == [1]) qs,
     safeVisits 100 (fun _ => false) qs,(selected 100 qs).length,
     [100,200,201].map fun a => k.ledger.state.current a 0)

-- Two token writes and a registry lookup occur between pool calls.
#guard probe [call 100 [1],call 200,call 202,call 201,call 100 [1]] ==
  some (true,true,2,[2,7,9])
-- Check the pool's input even on discard. Reject an unknown peer.
#guard probe [call 200,call 100 [] false] == some (false,true,1,[0,7,0])
#guard probe [call 204] == some (false,true,0,[0,0,0])
-- Unrestricted peer inputs do not grant permission to mutate pool slots.
#guard probe [call 203,call 100 [1]] == some (true,false,1,[2,0,0])
#guard probe [call 203 [] false,call 100 [1]] == some (true,true,1,[1,0,0])

end FormalEVM.TestServiceRootAudits

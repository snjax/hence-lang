import FormalEVM.IR.Auto.ServiceRoots

namespace FormalEVM.TestServiceRoots
open World World.Execution IR.Auto.ServiceReplay IR.Auto.ServiceReplay.ServiceRoots Proof

-- A closed graph needs only a frame-level check on the direct inputs.
example {ds roots : List Bundle.Item} {j : State} {xs : List Request}
    (proof : Histories roots ds j (fun _ _ => True))
    (fit : ∀ i ∈ xs, i.frame.value = 0 ∧ i.frame.owner ∈ Bundle.sites roots ∧
      i.frame.codeAt = i.frame.owner) :
    ∃ qs k, driveJournal j xs = some (qs,k) ∧ k.ledger.code = j.ledger.code ∧
      ∀ d ∈ roots, quiet d.target qs = true → ∃ last,
        Recorded d.image d.target (fun _ _ => True) d.post (selected d.target qs) last ∧
        k.ledger.state.current d.target = last.current := by
  obtain ⟨qs,k,ran,_,code,seen,_,each⟩ := proof (fun _ _ => True) xs
    (freeCalls fun i h => ⟨(fit i h).1,(fit i h).2.1,(fit i h).2.2,fun _ => trivial⟩)
  exact ⟨qs,k,ran,code,fun d mem pass => each d mem (quiet_stable seen pass)⟩

private def counter : Bytes := [0x5f,0x54,0x60,1,0x01,0x5f,0x55,0]
private def host (owner : UInt8) : Bytes := [0x5f,0x5f,0x5f,0x5f,0x5f,0x60,owner,0x5a,0xf1,0]
private def staticHost (owner : UInt8) : Bytes := [0x5f,0x5f,0x5f,0x5f,0x60,owner,0x5a,0xfa,0]
private def world : State :=
  {ledger := {state := {}, code := fun a =>
    if a = 100 then counter else if a = 200 then host 100 else
    if a = 201 then (host 100).dropLast ++ [0x5f,0x5f,0xfd] else
    if a = 202 then staticHost 100 else if a = 203 then staticHost 101 else
    if a = 101 then [0x5f,0x54,0] else
    if a = 204 then host 102 else if a = 205 then host 101 else
    if a = 102 then [0x5f,0x5f,0xfd] else []}}
private def call (owner : Address) (keep := true) : Request :=
  {frame := ⟨owner,owner,300,0,[],100000,false⟩, keep, opening := some {}}
private def playback (xs : List Request) :=
  (driveJournal world xs).map fun (qs,k) =>
    ((selected 100 qs).map (fun (q : RecordedCall) => q.entry.ledger.state.current 100 0),
     (selected 200 qs).map RecordedCall.keep,quiet 100 qs,quiet 200 qs,k.ledger.state.current 100 0)

-- The first successful host call changes the counter seen at the next
-- direct entry. Filtering out the host cannot yield an isolated counter run.
#guard playback [call 200,call 100,call 200 false,call 100] ==
  some ([1,2],[true,false],false,true,3)
-- The discarded host call also visits the counter. Its nested write rolls back.
#guard playback [call 100,call 200 false,call 100] == some ([0,1],[false],true,true,2)
-- A failing parent also restores a successful child, even when keep is true.
#guard playback [call 100,call 201,call 100] == some ([0,1],[],true,true,2)
#guard (driveJournal world [call 201]).map (fun (qs,_) =>
  qs.map (fun (q : RecordedCall) => (q.receipt.exit.success,q.receipt.observed.length))) ==
  some [(false,1)]
example : ¬Admits [] (fun _ _ => True) (fun _ _ => True) world [call 200] := by
  rintro ⟨_,mem,_⟩
  exact List.not_mem_nil mem

private def visits (target : Address) (xs : List Request) :=
  (driveJournal world xs).map fun (qs,k) =>
    (quiet target qs, safeVisits target (fun _ => false) qs,
      qs.flatMap fun (q : RecordedCall) =>
        q.receipt.observed.map fun (o : Observation) => (o.frame.readOnly,o.exit.success),
      k.ledger.state.current target 0)

-- STATICCALL succeeds on SLOAD, fails on SSTORE. Neither writes the slot.
#guard visits 101 [call 203] == some (false,true,[(true,true)],0)
#guard visits 100 [call 202] == some (false,true,[(true,false)],0)
-- Ordinary CALL reverts. The parent commits, preserving child storage.
#guard visits 102 [call 204] == some (false,true,[(false,false)],0)
-- A plain CALL to a getter still needs semantic evidence. The filter
-- reports a candidate for the supplied rule, not evidence by itself.
#guard visits 101 [call 205] == some (false,false,[(false,true)],0)
#guard (driveJournal world [call 205]).map (fun (qs,_) =>
  safeVisits 101 (fun f => f.sender == 205) qs) == some true
-- A committed ordinary increment must not pass. A parent rollback or
-- discard restores the slot even when the child itself succeeds.
#guard visits 100 [call 200] == some (false,false,[(false,true)],1)
#guard visits 100 [call 201,call 200 false] == some (true,true,[(false,true),(false,true)],0)

-- Granting a selector never suffices without its semantic proof.
example {ds qs k owner} {permit : Frame → Bool} (seen : ServiceNetwork.Observed ds qs k)
    (pass : safeVisits owner permit qs = true) (rule : Preserves ds owner permit qs) :
    Stable owner qs := by
  fail_if_success exact static_stable seen pass
  exact safe_stable seen pass rule

end FormalEVM.TestServiceRoots

import FormalEVM.IR.Auto.ServiceProjection

namespace FormalEVM.TestServiceProjection
open World World.Execution Proof IR.Auto.ServiceReplay IR.Auto.ServiceReplay.ServiceRoots

-- A single-service audit can be instantiated for any installed owner.
-- Neither root stability nor a separately supplied nested receipt is required.
example {plan : List Bundle.Item} {d : Bundle.Item} {j k : State} {inputs : List Request}
    {qs : List RecordedCall} {allowed : Domain}
    (installed : Bundle.Installed plan j) (member : d ∈ plan)
    (initial : j.ledger.state.current d.target = d.post.current)
    (played : driveJournal j inputs = some (qs,k))
    (own : ∀ q ∈ qs, q.frame.owner = d.target →
      q.frame.codeAt = q.frame.owner ∧ allowed q.entry q.frame)
    (nested : Projection.Children d.target allowed qs) :
    ∃ calls last, Recorded d.image d.target allowed d.post calls last ∧
      k.ledger.state.current d.target = last.current ∧
      ∀ q ∈ qs, q.frame.owner = d.target → q ∈ calls := by
  obtain ⟨calls,last,ex,record,slots⟩ := Projection.recorded member initial
    (ServiceNetwork.observe installed played) played own nested
  exact ⟨calls,last,record,slots,fun _ mem here => ex.direct mem here⟩

-- Inverting the relation makes the rollback boundary explicit. It cannot
-- supply a discarded foreign subtree or omit a failed direct request.
example {owner : Address} {q : RecordedCall} {qs calls : List RecordedCall}
    (h : Projection.Extracts owner (q :: qs) calls) (away : q.frame.owner ≠ owner)
    (rollback : (q.keep && q.receipt.exit.success) = false) :
    Projection.Extracts owner qs calls := by
  cases h with
  | own => contradiction
  | skip _ _ rest => exact rest
  | via _ keep ok => simp [keep,ok] at rollback

example {owner : Address} {q : RecordedCall} {qs calls : List RecordedCall}
    (h : Projection.Extracts owner (q :: qs) calls) (own : q.frame.owner = owner) :
    ∃ rest, calls = q :: rest ∧ Projection.Extracts owner qs rest := by
  cases h with
  | own _ rest => exact ⟨_,rfl,rest⟩
  | skip | via => contradiction

private def invoke (a : UInt8) : Bytes :=
  [0x5f,0x5f,0x5f,0x5f,0x5f,0x60,a,0x5a,0xf1,0x50]
private def rollback : Bytes := [0x5f,0x5f,0xfd]
private def code (a : Address) : Bytes :=
  if a = 100 then [0x5f,0x54,0x60,1,0x01,0x5f,0x55,0] else
  if a = 200 then invoke 100 ++ invoke 100 ++ [0] else
  if a = 201 then invoke 200 ++ rollback else
  if a = 202 then invoke 201 ++ invoke 200 ++ [0] else []
private def world : State := {ledger := {state := {},code}}
private def call (owner : Address) (keep := true) (gas := 500000) : Request :=
  {frame := ⟨owner,owner,300,0,[],gas,false⟩, keep, opening := some {}}
private def probe (xs : List Request) :=
  (driveJournal world xs).map fun (qs,k) =>
    (qs.map (fun (q : RecordedCall) => (q.receipt.exit.success,q.receipt.observed.length)),
     safeVisits 100 (fun _ => false) qs, (selected 100 qs).length, k.ledger.state.current 100 0)

-- The successful foreign root sees four increments, two underneath a
-- reverted ancestor. A direct-only history would miss both committed writes.
#guard probe [call 202] == some ([(true,7)],false,0,2)
-- The parent discarded the entire subtree. The direct failure and discard
-- still need domain checks and retained receipts, but neither writes.
#guard probe [call 202 false,call 201,call 100 true 0,call 100 false] ==
  some ([(true,7),(false,3),(false,0),(true,0)],true,2,0)
#guard probe [call 100,call 202,call 100 false,call 200,call 100] ==
  some ([(true,0),(true,7),(true,0),(true,2),(true,0)],false,3,6)

end FormalEVM.TestServiceProjection

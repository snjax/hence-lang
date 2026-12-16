import FormalEVM.IR.Auto.ServiceLiquidityResolution
import FormalEVM.IR.Auto.ServiceRefusal

/-! A failed unconditional source guard precludes every LP continuation.
    The checked entry path determines the gas cost, including warm reads. -/
namespace FormalEVM.IR.Auto.ServiceLiquidityEntry
open DSL.Service EVM World.Execution ServiceReplay
open FormalEVM.World hiding Bytes

def Method.guards (l : Layout) : Method → List Guard
  | .issue => .after l.deadline :: l.common
  | .burn => l.redeemed

variable {raw : List Nat} {deps : Imports} {code : Bytes} {q : Bucket.Plan}
  {ts : Targets} {receiver : Nat} {hs : List Header} {rs : List Decoder}
  {first add remove : Nat} {issueName burnName : String} {l : Layout} {h : Header}

/-- The deadline may be fused into the ABI gate, but still belongs to
    the mandatory checks shared by both issuance branches. -/
theorem Method.passed {d : Snapshot} {s : Storage.State} {m : Method}
    (time : h.before = m.before l) (header : h.accepts d = true)
    (branch : (m.branch s).admits l d s) : passes d (m.guards l) := by
  cases m with
  | issue =>
    simp only [Header.accepts,time,Method.before,Bool.and_eq_true,decide_eq_true_eq] at header
    refine ⟨header.2,?_⟩
    by_cases zero : s.current 1 = 0 <;>
      simp only [Method.branch,zero,↓reduceIte,Branch.admits] at branch <;> exact branch.2.1
  | burn => exact branch.2

theorem Resolved.refused {j : State} {f : World.Frame} {b : Branch} {z : Cut}
    {cap : Nat} (step : Resolved code j f first add remove l h b z cap)
    (denied : ¬ (h.accepts (snapshot (start j f)) = true ∧
      b.admits l (snapshot (start j f)) (project j f.owner))) : ServiceReplay.refused j f := by
  obtain ⟨g,_,_,run⟩ := step
  have actual := run (fun _ p => eval j p) (fun _ _ => rfl)
  simp only [outcome,denied,↓reduceIte] at actual
  split at actual
  · refine ⟨120,actual.trans ?_⟩
    unfold Gate.refusal
    split <;> rfl
  · exact ⟨115+g+5,actual⟩

theorem Paths.refused
    (paths : Paths code hs rs first add remove (GatedBucket.rejectPC q) issueName burnName l)
    (a : Decoding raw deps code q ts receiver hs rs)
    (linkedLayout : linked raw deps l issueName burnName = true)
    {p : Program} (src : Translation raw deps p) (m : Method)
    {j : State} {f : World.Frame} (img : j.ledger.code f.codeAt = code)
    (native : World.Calls.precompile f.codeAt = false)
    (hit : Region.sig (Pure.input f) = ServiceRoute.tag (m.endpoint issueName burnName))
    (failed : ¬ passes (snapshot (start j f)) (m.guards l)) : ServiceReplay.refused j f := by
  obtain ⟨h,_,_,time,step⟩ := (paths.resolve a linkedLayout src m).2 j f img native hit
  exact Resolved.refused step fun ok => failed (Method.passed time ok.1 ok.2)

end FormalEVM.IR.Auto.ServiceLiquidityEntry

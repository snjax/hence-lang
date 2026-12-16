import FormalEVM.IR.Auto.ServiceTimedPath
import FormalEVM.IR.Auto.ServiceAdmissionPath
import FormalEVM.IR.Auto.ServiceGuardPrefix
import FormalEVM.IR.Auto.Batch.FrameCost

/-! Compose a named service entry with a metered decoder or guard. The
    public price can be evaluated from the endpoint alone. Its lookup in
    the header table is justified by the checked ABI and unique names. -/
namespace FormalEVM.IR.Auto.ServiceReplay
open DSL.Service EVM World.Execution

def namedCost (q : Bucket.Plan) (hs : List Header) (e : Endpoint) (fee : Nat) : Nat :=
  Batch.Timed.Calls.routing q (ServiceRoute.tag e) +
    ((hs.find? (·.name == e.name)).map Header.gas).getD 0 + fee

theorem Admission.uniqueNames {raw : List Nat} {deps : Imports} {code : Bytes} {q : Bucket.Plan}
    {ts : Targets} {receiver : Nat} {hs : List Header} {p : Program}
    (a : Admission raw deps code q ts receiver hs) (src : Translation raw deps p) :
    (hs.map Header.name).Nodup := by
  have names := a.matched
  unfold headers at names
  rw [translated src] at names
  exact (of_decide_eq_true (Bool.and_eq_true_iff.mp names).1).2

theorem Admission.named {raw : List Nat} {deps : Imports} {code : Bytes} {q : Bucket.Plan}
    {ts : Targets} {receiver : Nat} {hs : List Header} {p : Program} {e : Endpoint}
    (a : Admission raw deps code q ts receiver hs)
    (src : Translation raw deps p) (entry : e ∈ p.endpoints)
    (d : Snapshot) (hit : Region.sig d.input = ServiceRoute.tag e) :
    ∃ h ∈ hs, h.matchesSource p ts e = true ∧ hs.find? (·.name == e.name) = some h ∧
      ReadPath code d ⟨5,[],[]⟩ (Batch.Timed.Calls.routing q (ServiceRoute.tag e) + h.gas)
        ⟨if h.accepts d then h.body else GatedBucket.rejectPC q,[],[]⟩ := by
  have unique := a.uniqueNames src
  obtain ⟨h,m,bound,steps⟩ := a.enter src entry d hit
  have key := (of_decide_eq_true (Bool.and_eq_true_iff.mp bound).1).1
  have chosen : hs.find? (·.name == e.name) = some h := by
    cases found : hs.find? (·.name == e.name) with
    | none => exact False.elim (List.find?_eq_none.mp found h m (by simp [key]))
    | some y =>
      have same := List.find?_some found
      exact congrArg some (ServiceGuardPrefix.byKey Header.name unique
        (List.mem_of_find?_eq_some found) m ((eq_of_beq same).trans key.symm))
  have cost : GatedBucket.cost q d.input = Batch.Timed.Calls.routing q (Region.sig d.input) := rfl
  rw [cost,hit] at steps
  exact ⟨h,m,bound,chosen,steps⟩

theorem Admission.timed {raw : List Nat} {deps : Imports} {code : Bytes} {q : Bucket.Plan}
    {ts : Targets} {receiver : Nat} {hs : List Header} {p : Program} {e : Endpoint}
    {body pc fee : Nat} {stack : List Nat} {ok : Prop}
    (a : Admission raw deps code q ts receiver hs)
    (src : Translation raw deps p) (entry : e ∈ p.endpoints)
    (recorded : hs.any (fun h => h.name == e.name && h.body == body && h.before.isNone) = true)
    (d : Snapshot) (hit : Region.sig d.input = ServiceRoute.tag e)
    (path : TimedPath code d ⟨body,[],[]⟩ ok pc (GatedBucket.rejectPC q) stack fee) :
    ∃ h ∈ hs, h.matchesSource p ts e = true ∧ h.before = none ∧
      TimedPath code d ⟨5,[],[]⟩ (h.accepts d = true ∧ ok) pc (GatedBucket.rejectPC q) stack
        (namedCost q hs e fee) := by
  obtain ⟨h,m,bound,chosen,steps⟩ := a.named src entry d hit
  have key := (of_decide_eq_true (Bool.and_eq_true_iff.mp bound).1).1
  have unique := a.uniqueNames src
  obtain ⟨g,mg,good⟩ := List.any_eq_true.mp recorded
  simp only [Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at good
  have eq := ServiceGuardPrefix.byKey Header.name unique m mg (key.trans good.1.1.symm)
  subst g
  refine ⟨h,m,bound,good.2,?_⟩
  rw [good.1.2] at steps
  simp only [namedCost,chosen,Option.map_some,Option.getD_some]
  refine TimedPath.first steps (Nat.le_add_right _ _) ?_
  rw [Nat.add_sub_cancel_left]
  refine TimedPath.fork (by decide) And.left ?_
  intro pass
  simpa only [pass,true_and] using path

end FormalEVM.IR.Auto.ServiceReplay

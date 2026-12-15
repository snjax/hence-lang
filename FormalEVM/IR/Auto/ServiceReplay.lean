import FormalEVM.DSL.Service.Source
import FormalEVM.IR.GatedService

/-! Bind a proposed name → PC map to the original service and gated runtime.
    A dispatch certificate stops at the first instruction of the selected
    ABI handler. In particular it does not justify that handler's decoder. -/
namespace FormalEVM.IR.Auto.ServiceReplay
open EVM DSL.Service ServiceRoute

abbrev Targets := List (String × Nat)

def arm (targets : Targets) (e : Endpoint) : Bucket.Method :=
  ⟨tag e, ((targets.find? (fun t => t.1 == e.name)).map Prod.snd).getD 0⟩

def source (raw : List Nat) (deps : Imports) (q : Bucket.Plan) (targets : Targets) : Bool :=
  match parse raw deps with
  | .error _ => false
  | .ok p => decide (p.valid = true ∧ p.receive.isSome = true ∧
      p.endpoints.map Endpoint.name = targets.map Prod.fst ∧
      (p.endpoints.map (arm targets)).Perm q.methods)

structure Certificate (raw : List Nat) (deps : Imports) (code : Bytes)
    (q : Bucket.Plan) (targets : Targets) (receiver : Nat) : Prop where
  parsed : source raw deps q targets = true
  checked : GatedBucket.check code q = true
  enabled : q.fallback = some receiver

variable {raw : List Nat} {deps : Imports} {code : Bytes}
  {q : Bucket.Plan} {targets : Targets} {receiver : Nat}

theorem Certificate.elaborated (h : Certificate raw deps code q targets receiver) :
    ∃ p, Translation raw deps p ∧ p.valid = true ∧ p.receive.isSome = true ∧
      p.endpoints.map Endpoint.name = targets.map Prod.fst ∧
      (p.endpoints.map (arm targets)).Perm q.methods ∧ Covers p q := by
  have parsed := h.parsed
  unfold source at parsed
  split at parsed
  · contradiction
  · rename_i p eq
    obtain ⟨ok,recv,labels,arms⟩ := of_decide_eq_true parsed
    refine ⟨p,⟨by rw [eq]; rfl⟩,ok,recv,labels,arms,?_⟩
    have perm := arms.map Bucket.Method.tag
    rw [List.map_map] at perm
    exact perm

/-- Every endpoint identified in the original source reaches exactly its
    named label. This implication applies also to a hit with dirty arguments. -/
theorem Certificate.endpoint (h : Certificate raw deps code q targets receiver)
    {p : Program} (parsed : Translation raw deps p) {e : Endpoint} (member : e ∈ p.endpoints)
    (i : Input) (hit : Region.sig i = tag e) :
    GatedBucket.target q i = (arm targets e).pc ∧
    Path code i ⟨5,[],[]⟩ (GatedBucket.cost q i) ⟨(arm targets e).pc,[tag e],[]⟩ := by
  obtain ⟨s,hs,_,_,_,arms,_⟩ := h.elaborated
  cases Translation.unique parsed hs
  have mem := arms.mem_iff.mp (List.mem_map_of_mem (f := arm targets) member)
  have chosen := (GatedBucket.selected (i := i) h.checked).mpr ⟨mem,hit⟩
  exact ⟨by simp [GatedBucket.target,chosen], GatedBucket.enter h.checked mem hit⟩

theorem Certificate.classify (h : Certificate raw deps code q targets receiver)
    {p : Program} (parsed : Translation raw deps p) (i : Input) :
    GatedService.Decision p q i (GatedBucket.target q i) := by
  obtain ⟨s,hs,_,_,_,_,link⟩ := h.elaborated
  cases Translation.unique parsed hs
  exact GatedService.classify h.checked link h.enabled i

end FormalEVM.IR.Auto.ServiceReplay

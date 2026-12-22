import Hence.IR.Auto.ServiceReplay
import Hence.IR.GatedServiceTail
import Hence.World.TailGraph
import Hence.World.TailNonempty

namespace Hence.IR.Auto.ServiceReplay
open DSL.Service World.Execution.Tail GatedService

private def width (e : Endpoint) := 4 + 32 * e.types.length

def staticSites (code : EVM.Bytes) (targets : Targets) (p : Program) :=
  p.endpoints.map fun e => site code (arm targets e).pc (width e)

def staticCheck (raw : List Nat) (deps : Imports) (code : EVM.Bytes) (targets : Targets) : Bool :=
  match (parse raw deps).toOption with
  | none => false
  | some p =>
    p.endpoints.all (fun e => prefixOK code (arm targets e).pc (width e)) &&
    Graph.all Nonempty.target code (staticSites code targets p)

theorem Certificate.staticTails {raw : List Nat} {deps : Imports} {code : EVM.Bytes}
    {q : Bucket.Plan} {targets : Targets} {receiver : Nat} {p : Program}
    (h : Certificate raw deps code q targets receiver)
    (ok : staticCheck raw deps code targets = true) (src : Translation raw deps p) :
    TailIndependent code p := by
  obtain ⟨s,hs,_,_,_,arms,_⟩ := h.elaborated
  cases Translation.unique src hs
  unfold staticCheck at ok
  rw [src.decoded] at ok
  obtain ⟨prefixes,graph⟩ := Bool.and_eq_true_iff.mp ok
  intro j f e img mem hit full bs
  have armMem := arms.mem_iff.mp (List.mem_map_of_mem (f := arm targets) mem)
  have pre := List.all_eq_true.mp prefixes _ mem
  refine tailOfBody h.checked img armMem hit pre (Nat.le_add_right 4 _) full ?_ bs
  exact Graph.bodies (jump := Nonempty.target) Nonempty.transport graph
    (site code (arm targets e).pc (width e)) (List.mem_map_of_mem (f :=
      fun a => site code (arm targets a).pc (width a)) mem)

end Hence.IR.Auto.ServiceReplay

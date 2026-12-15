import FormalEVM.IR.Auto.Interfaces
import FormalEVM.IR.Auto.Remote.Local.Deployment
import FormalEVM.IR.Indexed
import FormalEVM.Proof.Library

namespace FormalEVM.IR.Auto.FrameProof.Remote.Local
open EVM DSL.Fixed World.Execution
set_option maxRecDepth 10000
set_option maxHeartbeats 900000

/-- Proves execution is modeled for these headers. No claim of ABI success,
truth of the returned value or support for other methods of this image. -/
def Serves (methods : List Header) (code : Bytes) : Prop :=
  ∀ ⦃images : Images⦄ ⦃addr caller : World.Address⦄ ⦃req : Request⦄,
    World.Calls.precompile addr = false → images addr = code →
    req.target = addr.val → req.method ∈ methods → Supported images caller req

variable {c : Bytes} {methods : List Header} {limit : Nat}

theorem servesAll (h : TotalImage c) : Serves methods c := by
  intro images addr caller req native loaded target _
  exact (h native loaded).supported target

/-- The check uses the selector of each declared signature to choose a
bucket in the real bytecode. Every branch of its tail must be modeled,
including dispatch collisions, unknown arguments, and possible reverts. -/
def checkTags (tags : List Nat) (c : Bytes) (limit := 256) : Bool :=
  Indexed.check c &&
  (List.range 32).all (fun i => decide (Indexed.entry c i ∈ jumpdests c)) &&
  tags.all fun tag => analyze c limit (Indexed.entry c (Indexed.slot tag)) [none]

theorem tagged {tags : List Nat} {i : Input} {e : Storage.Env} {gas : Nat} {s : Storage.State}
    (ok : checkTags tags c limit = true) (used : Region.sig i ∈ tags) :
    (Storage.run c i e gas s).1 ≠ .unsupported := by
  obtain ⟨router,paths⟩ := (Bool.and_eq_true _ _).mp ok
  obtain ⟨dispatch,dests⟩ := (Bool.and_eq_true _ _).mp router
  have path := Indexed.route (i := i) dispatch (fun i =>
    of_decide_eq_true (List.all_eq_true.mp dests _ (List.mem_range.mpr i.isLt)))
  apply afterPrefix (limit := limit) path
  exact List.all_eq_true.mp paths _ used

def checkIndexed (methods : List Header) (c : Bytes) (limit := 256) : Bool :=
  checkTags (methods.map fun h => methodID h.canonical) c limit

theorem indexed (ok : checkIndexed methods c limit = true) : Serves methods c := by
  intro images addr caller req native loaded target used j f child
  have called : f.codeAt = addr := Fin.ext (child.target.symm.trans target)
  have tag : Region.sig (World.Pure.input f) = methodID req.method.canonical := by
    simp only [Region.sig, World.Pure.input, child.abi, calldata, Proof.Inline.read_prefix, read_write]
    exact Nat.mod_eq_of_lt (methodID_lt _)
  have good : (localRun j f).1 ≠ .unsupported := by
    unfold localRun
    rw [child.imagesEq,called,loaded]
    exact tagged ok (List.mem_map.mpr ⟨_,used,tag.symm⟩)
  rw [run_storage (by rw [called,native]) good, observe]
  cases h : (localRun j f).1
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩
  · exact False.elim (good h)

/-- Other supported dispatchers can use the original all-input validator. -/
def checkMethods (methods : List Header) (c : Bytes) (limit := 256) : Bool :=
  checkIndexed methods c limit || check c limit

theorem serves (ok : checkMethods methods c limit = true) : Serves methods c := by
  rcases Bool.or_eq_true _ _ |>.mp ok with h | h
  · exact indexed h
  · exact servesAll (totalImage h)

variable {images : Images} {ns : List Nat} {codes : List Bytes}

theorem registeredMethods (available : ∀ code ∈ codes, Serves methods code)
    (ok : registered images codes ns = true) : InterfacesOn methods images ns := by
  intro caller req target used
  have installed := List.all_eq_true.mp ok req.target target
  split at installed
  next fit =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at installed
    exact available _ (List.contains_iff_mem.mp installed.2)
      (addr := ⟨req.target,fit⟩) installed.1 rfl rfl used
  · contradiction

theorem fromMethods {σ : Type} {rt : Bytes} {addr : World.Address}
    {peers : Images} {targets : σ → List Nat} {result : DSL.Fixed.Flow σ}
    (available : ∀ code ∈ codes, Serves methods code)
    (ok : configured rt addr peers targets result codes = true) :
    ∀ a, result = .done a →
      InterfacesOn methods (fun b => if b = addr then rt else peers b) (targets a) := by
  intro a h
  rw [h] at ok
  exact registeredMethods available ok

theorem fromMethodBytes {σ : Type} {rt : Bytes} {addr : World.Address}
    {peers : Images} {targets : σ → List Nat} {result : DSL.Fixed.Flow σ}
    (ok : (configured rt addr peers targets result codes &&
      codes.all (fun code => checkMethods methods code limit)) = true) :
    ∀ a, result = .done a →
      InterfacesOn methods (fun b => if b = addr then rt else peers b) (targets a) := by
  obtain ⟨installed,available⟩ := (Bool.and_eq_true _ _).mp ok
  exact fromMethods (fun code h => serves (List.all_eq_true.mp available code h)) installed

end FormalEVM.IR.Auto.FrameProof.Remote.Local

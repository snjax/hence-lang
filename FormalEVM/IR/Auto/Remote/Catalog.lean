import FormalEVM.IR.Auto.Registry

namespace FormalEVM.IR.Auto.FrameProof.Remote
open EVM

/-- A reusable certificate about the exact runtime bytes. Only a result of
the interpreter is needed, including reverts and exceptional termination. -/
def TotalImage (code : Bytes) :=
  ∀ {images : Images} {a : World.Address}, World.Calls.precompile a = false →
    images a = code → Peer images a

variable {code : Bytes} {codes : List Bytes} {images : Images} {ns : List Nat}

theorem TotalImage.pure {quote : Input → Bill}
    (body : ∀ i gas, EVM.run code i gas = (quote i).settle gas) : TotalImage code :=
  fun native installed => Peer.pure native installed body

theorem TotalImage.storage
    (body : ∀ i e gas s, (Storage.run code i e gas s).1 ≠ .unsupported) :
    TotalImage code :=
  fun native installed => Peer.storage native installed body

def Catalog (codes : List Bytes) := ∀ c ∈ codes, TotalImage c

theorem Catalog.nil : Catalog [] := by simp [Catalog]

theorem Catalog.cons (head : TotalImage code) (tail : Catalog codes) :
    Catalog (code :: codes) := by
  intro c mem
  rcases List.mem_cons.mp mem with rfl | h
  · exact head
  · exact tail c h

/-- Compare bytes, including lengths. A precompile or an out-of-range
address does not qualify through this all-input image adapter. -/
def registered (images : Images) (codes : List Bytes) (ns : List Nat) : Bool :=
  ns.all fun n =>
    if h : n < 2^160 then
      !World.Calls.precompile ⟨n,h⟩ && codes.contains (images ⟨n,h⟩)
    else false

theorem Catalog.checked (available : Catalog codes)
    (ok : registered images codes ns = true) : RegistryOn images ns := by
  induction ns with
  | nil => exact ⟨[],rfl,.nil⟩
  | cons n rest ih =>
    simp only [registered, List.all_cons, Bool.and_eq_true] at ok
    obtain ⟨ps,eq,tail⟩ := ih ok.2
    have head := ok.1
    split at head
    next fit =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at head
      have native : World.Calls.precompile ⟨n,fit⟩ = false := head.1
      have mem : images ⟨n,fit⟩ ∈ codes := List.contains_iff_mem.mp head.2
      exact ⟨⟨n,fit⟩ :: ps, by simp [eq], .cons (available _ mem native rfl) tail⟩
    · contradiction

end FormalEVM.IR.Auto.FrameProof.Remote

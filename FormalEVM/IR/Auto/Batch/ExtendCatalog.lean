import FormalEVM.IR.Auto.Batch.ProfileHistory

/-! Extend a proved catalog without changing the provider bytecode,
    postcondition or event decoder. A fixed scope can justify additional
    readers which cannot work for every scope. -/
namespace FormalEVM.IR.Auto.Batch.Leaf
open DSL.Fixed
variable {Scope : Type}

def Profile.atScope (p : Profile Scope) (live : Scope) : Profile Unit :=
  ⟨p.code,p.spec,fun _ => p.repr live,p.events,p.output,p.cap⟩

def Catalog.atScope (c : Catalog Scope) (live : Scope) : Catalog Unit where
  profile := c.profile.atScope live
  entries := c.entries
  stable := fun _ _ _ _ h eq => c.stable h eq
  implemented := by
    intro h mem j f native image _ zero size tag clean _ s rep
    exact c.implemented h mem j f native image zero size tag clean live s rep

def Catalog.extend (c : Catalog Scope) (extra : List Header)
    (certified : ∀ h ∈ extra, c.profile.Method h) : Catalog Scope where
  profile := c.profile
  entries := c.entries ++ extra
  stable := c.stable
  implemented h mem := (List.mem_append.mp mem).elim (c.implemented h) (certified h)

/-- The profile index prevents mixing receipts from different providers.
The header is linked to the declaration, including outputs and mutability. -/
structure Binding {Scope : Type} (p : Profile Scope) where
  entry : Header
  checked : p.Method entry
  declared : (p.spec.method entry.name).bind (fun x => header? x.toSignature) = some entry

private theorem bound {p : Profile Scope} (bs : List (Binding p)) :
    ∀ h ∈ bs.map Binding.entry, p.Method h := by
  intro h mem
  obtain ⟨row,_,rfl⟩ := List.mem_map.mp mem
  exact row.checked

def Profile.catalog (p : Profile Scope) (stable : p.Persistent)
    (bs : List (Binding p))
    (_fresh : (bs.map (·.entry.name)).Nodup := by decide +kernel) : Catalog Scope :=
  ⟨p,bs.map Binding.entry,stable,bound bs⟩

def Catalog.add (c : Catalog Scope) (bs : List (Binding c.profile))
    (_fresh : (c.entries.map (·.name) ++ bs.map (·.entry.name)).Nodup := by decide +kernel) :=
  c.extend (bs.map Binding.entry) (bound bs)

end FormalEVM.IR.Auto.Batch.Leaf

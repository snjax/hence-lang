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

end FormalEVM.IR.Auto.Batch.Leaf

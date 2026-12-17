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
  fixed := c.fixed
  permit := c.permit
  special := c.special.map fun r => ⟨r.entry,r.abi,r.declared,
    fun j f n img z sz tag ok _ => r.checked j f n img z sz tag ok live⟩
  stable := fun _ _ _ _ h eq => c.stable h eq
  implemented := by
    intro h mem j f ok native image _ zero size tag clean _ s rep
    exact c.implemented h mem j f ok native image zero size tag clean live s rep

def Catalog.restrict (c : Catalog Scope) (permit : Filter)
    (narrow : ∀ h f, permit h f = true → c.permit h f = true := by intros; rfl) :
    Catalog Scope where
  profile := c.profile
  fixed := c.fixed
  permit := permit
  special := c.special
  stable := c.stable
  implemented h mem j f ok := c.implemented h mem j f (narrow h f ok)

def Catalog.extend (c : Catalog Scope) (extra : List Header)
    (certified : ∀ h ∈ extra, c.profile.Checked c.permit h) : Catalog Scope where
  profile := c.profile
  fixed := c.fixed ++ extra
  permit := c.permit
  special := c.special
  stable := c.stable
  implemented h mem := (List.mem_append.mp mem).elim (c.implemented h) (certified h)

/-- The profile index prevents mixing receipts from different providers.
The header is linked to the declaration, including outputs and mutability. -/
structure Binding {Scope : Type} (p : Profile Scope) (permit : Filter := unrestricted) where
  entry : Header
  checked : p.Checked permit entry
  declared : (p.spec.method entry.name).bind (fun x => header? x.toSignature) = some entry

private theorem bound {p : Profile Scope} {permit : Filter} (bs : List (Binding p permit)) :
    ∀ h ∈ bs.map Binding.entry, p.Checked permit h := by
  intro h mem
  obtain ⟨row,_,rfl⟩ := List.mem_map.mp mem
  exact row.checked

def Profile.catalog (p : Profile Scope) (stable : p.Persistent)
    {permit : Filter} (bs : List (Binding p permit))
    (_fresh : (bs.map (·.entry.name)).Nodup := by first | decide +kernel | exact of_decide_eq_true rfl) : Catalog Scope :=
  ⟨p,bs.map Binding.entry,stable,permit,bound bs,[]⟩

def Catalog.add (c : Catalog Scope) (bs : List (Binding c.profile c.permit))
    (_fresh : (c.entries.map (·.name) ++ bs.map (·.entry.name)).Nodup := by first | decide +kernel | exact of_decide_eq_true rfl) :=
  c.extend (bs.map Binding.entry) (bound bs)

def Catalog.includeSpecial (c : Catalog Scope) (rows : List (Special c.profile))
    (_fresh : (c.entries.map (·.name) ++ rows.map (·.entry.name)).Nodup :=
      by first | decide +kernel | exact of_decide_eq_true rfl) : Catalog Scope :=
  {c with special := c.special ++ rows}

end FormalEVM.IR.Auto.Batch.Leaf

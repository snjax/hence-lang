import Hence.Core.Sound.History

/-! Where the libraries of a contract stand.

A certificate names the address of a library and its code. That this address belongs to nobody else is no premise. It
follows from the one that is there, that the account has the code of the library or none when it is asked: every contract
of the family has code, and another one. -/
namespace Hence.Core
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution Storage Sound

namespace Open

/-- Computed: no contract of the family has the code of a library, whatever stands in its holes. -/
def Separate (cs : List Child) : Prop :=
  ∀ C ∈ cs, ∀ L ∈ C.package.libraries, ∀ D ∈ cs, D.package.differs L.runtime = true

instance (cs : List Child) : Decidable (Separate cs) := inferInstanceAs (Decidable (∀ C ∈ cs, _))

/-- When a contract of a closed group asks a library, no contract of the family stands at the address of the library.
`v.ours` are all of them that existed when the visit began. The contract itself is one, and by `Package.bound` its
certified callees are others. -/
def Elsewhere (cs : List Child) : Prop :=
  ∀ [H : Hash] (asked before : List Bytes) (F : Origins) (u : Chain) (log : List Deed) (w : Chain),
    Standing cs F before u → (∀ b ∈ before, b ∈ asked) →
    History cs asked u log w → ¬ Collides H (risk cs) asked → ∀ G, Closed asked log G →
    ∀ v, .visit v ∈ log → G v.frame.owner v.contract → (v.frame.owner,v.contract) ∈ v.ours ∧
      ∀ x ∈ v.talks, ∀ t b, x.result = .called t b → ∀ L, v.contract.package.library x = some L →
        ∀ a D, (a,D) ∈ v.ours → a ≠ L.place

theorem Certificate.elsewhere {cs : List Child} (cert : Certificate cs) (separate : Separate cs) : Elsewhere cs := by
  intro H asked before F u log w standing sub past safe G closed v mem inside
  have ⟨fits,_,_⟩ := (past.plain G.wide F standing.limits).explained (K := .plain cs G.wide F standing.limits) cert
    (cert.loose rfl rfl) safe (standing.rested (K := .plain cs G.wide F standing.limits) cert sub safe Standing.since) closed.wide
  have ⟨mine,known,codes⟩ := (fits _ mem (.inl inside)).placed
  refine ⟨mine,fun x m t b e L look a D there same => ?_⟩
  have member : D ∈ cs := known _ there
  have code := codes x m t b e a D there
  subst same
  rcases (closed v mem inside).2 x m L look t b e with h | h
  · exact Package.differs_image (separate _ (known _ mine) L (Package.library_mem look) D member) (h.code ▸ code)
  · exact code.solid (cert.code D member) h.code

end Open
end Hence.Core

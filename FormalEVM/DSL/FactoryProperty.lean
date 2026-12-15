import FormalEVM.DSL.Property
import FormalEVM.DSL.Source.Factory

namespace FormalEVM.DSL.Property.Factory

def parse (raw query : List Nat) : Except String Expr := do
  let (d,_) ← Source.Factory.elaborate raw
  observable d query

/-- The source fixes the constructor, even though only post-deployment calls
    must respect the requested order. -/
def Claim (raw query : List Nat) (order : Order := .nondecreasing) : Prop :=
  ∃ f e, Source.Factory.Translation raw f ∧ (parse raw query).toOption = some e ∧
    (∀ s, Ordered e s s order) ∧ Monotone f.program.contract e order

variable {raw query : List Nat} {ord : Order} {f : Source.Factory} {e : Expr}

theorem Claim.resolve (claim : Claim raw query ord)
    (source : Source.Factory.Translation raw f) (parsed : (parse raw query).toOption = some e) :
    (∀ s, Ordered e s s ord) ∧ Monotone f.program.contract e ord := by
  obtain ⟨g,h,t,p,ok⟩ := claim
  obtain rfl := Option.some.inj (source.decoded.symm.trans t.decoded)
  obtain rfl := Option.some.inj (parsed.symm.trans p)
  exact ok

theorem Claim.histories (claim : Claim raw query ord)
    (source : Source.Factory.Translation raw f) (parsed : (parse raw query).toOption = some e)
    {a b : State} (h : History f.program.contract a b) : Ordered e a b ord :=
  let facts := claim.resolve source parsed
  History.ordered facts.1 facts.2 h

end FormalEVM.DSL.Property.Factory

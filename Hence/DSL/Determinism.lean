import Hence.DSL.Semantics

namespace Hence.DSL

/-- Execution already fixes the trace and result. For the same input and
    reply sequence, agreement must also cover every key of the final state.
    This is an at-most-one property. Existence needs a separate witness. -/
def Method.Determined (d : Contract) (m : Method) : Prop :=
  ∀ c replies p, m.execute c replies = some p →
    ∀ a b, p.realizes d c.read a → p.realizes d c.read b → a = b

/-- The entry is the initializer selected by the verified source translation,
    including any constructor parameters. -/
def Contract.Determined (d : Contract) (entry : Method) : Prop :=
  ∀ m ∈ entry :: d.methods, m.Determined d

end Hence.DSL

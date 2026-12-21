import Hence.DSL.Fixed.Protocol

namespace Hence.DSL.Fixed

/-- Public fields exported by a reusable model, independent of the storage layout. -/
structure Projection (σ : Type) where
  field : String
  output : Atom
  read : σ → Nat

namespace Projection
variable {σ : Type}

abbrev endpoint (name : String) (v : Projection σ) : Endpoint σ :=
  query name [] v.output fun s _ => show Flow Nat from pure (v.read s)

def resolve (schema : List (Projection σ)) (base : List (Endpoint σ))
    (views : List (String × String)) : Except String (List (Endpoint σ)) := do
  let mut names := base.map (·.header.name)
  let mut result := []
  for (name,field) in views do
    if names.contains name then throw s!"method {name} already exists"
    let [v] := schema.filter (·.field == field)
      | throw s!"unknown or ambiguous scalar field {field}"
    names := name :: names
    result := endpoint name v :: result
  return result.reverse

/-- This binds both the advertised ABI and the complete bodies. The
    caller supplies names parsed from the approved bytes. No absent,
    additional or substituted method can satisfy the equality. -/
def Realizes (schema : List (Projection σ)) (base : List (Endpoint σ))
    (parsed : Except String (List (String × String))) (methods : List (Endpoint σ)) : Prop :=
  ∃ rows, (parsed.bind (resolve schema base)).toOption = some rows ∧ methods = base ++ rows

theorem realizes (schema : List (Projection σ)) (base : List (Endpoint σ))
    (parsed : Except String (List (String × String))) (methods : List (Endpoint σ))
    (valid : (parsed.bind (resolve schema base)).toOption.isSome = true)
    (eq : methods = base ++ (parsed.bind (resolve schema base)).toOption.get valid) :
    Realizes schema base parsed methods :=
  ⟨_, (Option.some_get valid).symm, eq⟩

end Projection
end Hence.DSL.Fixed

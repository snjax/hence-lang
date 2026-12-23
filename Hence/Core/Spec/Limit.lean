import Hence.Core.Spec.Meaning

/-! A bound for the values of one table that holds in every state a history reaches. It is not a
part of the specification: it is computed from it and proved, see `Tally`. -/
namespace Hence.Core.Spec

structure Limit where
  table : String
  keys : List Ty
  most : Nat
  deriving Repr, DecidableEq

/-- A key in storage is a machine word. -/
def Ty.key : Ty → Ty
  | .uint => .word 256
  | t => t

theorem keysFit_key : ∀ {ts : List Ty} {ks : List Nat}, keysFit (ts.map Ty.key) ks → keysFit ts ks
  | [], [], _ => trivial
  | t :: ts, k :: ks, h => ⟨by cases t <;> first | rfl | exact h.1,keysFit_key h.2⟩

def Limit.Holds (l : Limit) (s : State) : Prop := ∀ ks, keysFit l.keys ks → s l.table ks ≤ l.most

end Hence.Core.Spec

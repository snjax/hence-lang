import Hence.Core.Spec.Meaning

/-! A bound for the values of one table that holds in every state a history reaches. It is not a
part of the specification: it is computed from it and proved, see `Tally`. -/
namespace Hence.Core.Spec

structure Limit where
  table : String
  keys : List Ty
  most : Nat
  deriving Repr, DecidableEq

def Limit.Holds (l : Limit) (s : State) : Prop := ∀ ks, keysFit l.keys ks → s l.table ks ≤ l.most

end Hence.Core.Spec

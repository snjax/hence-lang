import Hence.IR.Auto.ServiceLimits
import Hence.IR.ServiceWords

/-! A price bound can only refer to a declared ABI parameter. Prove this for
    a list once, including repeated indices and an empty list of tests. -/
namespace Hence.IR.Auto.ServiceLimits

def inScope (arity : Nat) (gs : List Bound) : Bool :=
  gs.all fun g => decide (g.idx < arity)

theorem inScope.decoded {arity : Nat} {gs : List Bound} {i : EVM.Input} {xs : List Nat}
    (checked : inScope arity gs = true)
    (words : xs = ServiceRoute.values i.data 4 arity) :
    ∀ g ∈ gs, xs[g.idx]? = some (Token.arg i (4+32*g.idx)) := by
  intro g mem
  have lt : g.idx < arity := of_decide_eq_true (List.all_eq_true.mp checked g mem)
  rw [words,List.getElem?_eq_getElem (by simpa using lt)]
  simp [ServiceRoute.values,Token.arg]

end Hence.IR.Auto.ServiceLimits

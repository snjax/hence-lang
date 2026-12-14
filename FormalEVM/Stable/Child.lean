import FormalEVM.DSL.Examples.TokenComplete

namespace FormalEVM.Stable

/-- A successful token action called by this pool in a mutable frame. -/
def Child (s : DSL.State) (name : String) (args : List Nat) (next : DSL.State) : Prop :=
  ∃ events, DSL.Examples.Token.admits name {args,sender := 257,read := s} []
    {result := .success 1,trace := events} next

end FormalEVM.Stable

import FormalEVM.DSL.Fixed.Syntax

namespace FormalEVM.Tests.Simultaneous
open FormalEVM DSL.Fixed
open scoped DSL.Fixed
structure State where
  low : Nat
  high : Nat
def changed : Event := ⟨"Changed", [(.scalar .uint,true)]⟩
def debit (s : State) (n : Nat) : Flow (Result State) := do
  require (s.low ≤ s.high)
  update s { low += n, high -= n } emit changed(s.low)
def swap (s : State) : Flow (Result State) :=
  update s { low = s.high, high = s.low }
example : debit ⟨2,4⟩ 3 = .done ⟨⟨5,1⟩, [], [⟨changed,[2]⟩]⟩ := rfl
example : debit ⟨1,2⟩ 4 = .fail := rfl
example : swap ⟨1,2⟩ = .done ⟨⟨2,1⟩,[],[]⟩ := rfl
example : debit ⟨2^256-1,2^256-1⟩ 1 = .fail := rfl
/-- error: duplicate assignment in a simultaneous update -/
#guard_msgs in
def duplicate (s : State) : Flow (Result State) :=
  update s { low = 0, low += 1 }

end FormalEVM.Tests.Simultaneous

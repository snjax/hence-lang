import FormalEVM.IR.Auto.Batch.ServiceState
import FormalEVM.DSL.Examples.Quota
import FormalEVM.DSL.Examples.QuotaReport

namespace TestServiceEvery
open FormalEVM DSL DSL.Examples IR.Auto.Batch.ServiceState

private def a : Ambient := ⟨7,99,0,0⟩

private def error? {α : Type} : Except String α → Option String
  | .ok _ => none
  | .error e => some e

private def q : Book :=
  [(.scalar "version",2),(.field "limit" 0,3),(.field "used" 0,1),
   (.field "limit" (2^160 - 1),7)]

-- Reuse two unchanged DSL sources, covering simultaneous assignments and
-- transitions at both ends of the ABI address range.
#guard (error? (validate Quota a q)).isNone
#guard (error? (solve Quota a q [.credit (.field "used" 0) 3,
    .credit (.field "limit" 0) 1])).isNone
#guard error? (solve Quota a q [.credit (.field "used" (2^160 - 1)) 8]) ==
    some "universal invariant on stored account"
#guard error? (solve Quota a q [.credit (.field "used" 15) 1]) ==
    some "universal invariant on stored account"
#guard (error? (validate QuotaReport a
    [(.field "remaining" 15,10^24 - 1),(.field "spentMilli" 15,1000)])).isNone
#guard error? (validate QuotaReport a
    [(.field "remaining" 15,10^24 - 1),(.field "spentMilli" 15,1001)]) ==
    some "universal invariant on stored account"

private def verify (p : Expr) (s : Book := []) :=
  error? (validate {name := "Test", methods := [], invariants := [.every p]} a s)

-- Checking only explicitly represented accounts would accept both cases.
#guard verify (.lt (.lit 0) (.field "limit" (.arg 0))) q ==
    some "universal invariant outside support"
#guard verify (.eq (.div (.lit 1) (.field "limit" (.arg 0))) (.lit 1))
    [(.field "limit" 0,1)] == some "universal invariant outside support"
#guard verify (.lt (.lit 0) (.field "limit" (.arg 0))) ==
    some "universal invariant outside support"

-- Neither column of a relation is required to have an accompanying field.
private def pairs : Book := [(.relation "pair" 3 8,1),(.relation "pair" 5 5,2)]
private def absent (x y : Expr) : Expr := .eq (.relation "pair" x y) (.lit 0)
#guard verify (absent (.arg 0) (.addr 8)) pairs == some "universal invariant on stored account"
#guard verify (absent (.addr 3) (.arg 0)) pairs == some "universal invariant on stored account"
#guard verify (absent (.arg 0) (.arg 0)) pairs == some "universal invariant on stored account"
#guard (verify (absent (.arg 0) (.scalar "$self")) pairs).isNone
#guard (verify (absent (.arg 0) (.addr 8)) [(.relation "pair" (2^160) 8,1)]).isNone

-- An unseen address could violate a raw comparison even if all the probes
-- happened to pass. Reject these and unsupported binders before evaluation.
#guard verify (.ne (.arg 0) (.addr 55)) q == some "unsupported universal invariant"
#guard verify (.eq (.boundary 1 (.lit 3) (.boolean true)) (.lit 3)) ==
    some "unsupported universal invariant"
#guard verify (.eq (.field "foo" (.arg 1)) (.lit 0)) == some "unsupported universal invariant"

end TestServiceEvery

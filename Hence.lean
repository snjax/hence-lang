-- Every module of the engine is one of these or imported by one of them.
import Hence.Core.Arity
import Hence.Core.Spec.Carry
import Hence.Core.Spec.Constants
import Hence.Core.Spec.Import
import Hence.Core.Spec.Remaining
import Hence.Core.Sound.Passed
import Hence.Core.Sound.Times
import Hence.Core.Sound.Examples.Begin
import Hence.Core.Sound.Examples.Closed
import Hence.Core.Sound.Examples.Delegates
import Hence.Core.Sound.Examples.Stamp
import Hence.Core.Storage
import Hence.Core.Storage.Examples.Adversary
import Hence.Core.Theory.Audit
import Hence.Core.Theory.Examples.Kept
import Hence.Core.Theory.Refuted
import Hence.Core.Theory.Kept
import Hence.Core.Theory.Settle
import Hence.Theory

-- Every step that looks for a constant with a number of arguments has the right number.
#check_arities

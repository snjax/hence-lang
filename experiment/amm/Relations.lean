import ProtocolCore
import Notation

namespace AMM.Syntax
declare_syntax_cat ammChange
scoped syntax term:arg " += " term : ammChange
scoped syntax term:arg " -= " term : ammChange
scoped syntax term:arg " := " term : ammChange
scoped syntax "effects " "{" ammChange,+ "}" : term
scoped macro_rules
  | `(effects { $cs:ammChange,* }) => do
    let changes ← cs.getElems.mapM fun c => do
      match c with
      | `(ammChange| $k:term += $n) => `(Protocol.Change.credit $k $n)
      | `(ammChange| $k:term -= $n) => `(Protocol.Change.debit $k $n)
      | `(ammChange| $k:term := $n) => `(Protocol.Change.assign $k $n)
      | _ => Lean.Macro.throwUnsupported
    `([$changes,*])

scoped macro "transition " n:ident args:bracketedBinder* " := " b:term : command =>
  `(def $n $args* := $b)
end AMM.Syntax


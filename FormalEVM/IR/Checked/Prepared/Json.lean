import FormalEVM.DSL.Source.Prepared
import FormalEVM.IR.Checked.Contract
import Lean.Data.Json

namespace FormalEVM.DSL.Source.Prepared
open FormalEVM.DSL.Checked (Bin)

private def operation : Bin → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div"

def ast : Checked.Expr → Lean.Json
  | .arg i => .arr #["arg", Lean.toJson i]
  | .lit n => .arr #["lit", Lean.toJson n]
  | .bin op x y => .arr #[Lean.toJson (operation op), ast x, ast y]
  | .test .eq x y => .arr #["eq", ast x, ast y]
  | .test .lt x y => .arr #["lt", ast x, ast y]

/-- Untrusted compiler input. The proof re-parses the original byte list. -/
def describe (s : Checked.Prepared) : Lean.Json :=
  Lean.Json.mkObj [("kind","prepared"), ("selector",Lean.toJson s.selector),
    ("arity",Lean.toJson s.names.length), ("ast",ast s.result),
    ("seed",ast s.seed), ("fixed",Lean.toJson (s.fixed.map ast)),
    ("limit",Lean.toJson s.limit), ("epsilon",Lean.toJson s.epsilon)]

end FormalEVM.DSL.Source.Prepared

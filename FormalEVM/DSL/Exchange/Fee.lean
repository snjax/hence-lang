import FormalEVM.DSL.LP.Source
import FormalEVM.DSL.Standard

/-! Untrusted specialization hints. Translation still compares the complete
source with the instantiated model, including all checks and external calls. -/
namespace FormalEVM.DSL.SwapFee

private def quote (p : Source.Program) (name : String) : Except String Expr := do
  let some m := p.contract.method name | throw s!"missing quote {name}"
  unless m.toSignature = ⟨name,[.uint],.uint,.view⟩ && p.output m.toSignature == "uint256" do
    throw s!"wrong ABI for {name}"
  return m.result

private def direction (p : Source.Program) (stem : String) (x y : Expr) :
    Except String (Nat × Nat) := do
  let input ← quote p (stem ++ "InputPrice")
  let output ← quote p (stem ++ "OutputPrice")
  let .div (.mul (.mul (.arg 0) (.lit net)) out)
      (.add (.mul reserve (.lit scale)) (.mul (.arg 0) (.lit repeated))) := input
    | throw s!"unsupported {stem}InputPrice formula or rounding"
  unless out = y && reserve = x && repeated == net do
    throw s!"inconsistent reserves or fee in {stem}InputPrice"
  let num := Expr.mul (.mul x (.arg 0)) (.lit scale)
  let den := Expr.mul (.sub y (.arg 0)) (.lit net)
  unless output = .add (.div num den) (.lit 1) do
    throw s!"inconsistent fee, reserves or rounding in {stem}OutputPrice"
  return (net,scale)

/-- Infer one shared fee from all four expanded views. Keep the unreduced
operands, since the contract also bounds intermediate products. -/
def read (lp exchange : List Nat) : Except String (Nat × Nat) := do
  let p ← Source.parse exchange
    {interfaces := [("TokenABI", Standard.TokenABI)], base := some lp, ambient := true}
  let (net,scale) ← direction p "getEthToToken" (.scalar "$balance") (.response 0)
  let reverse ← direction p "getTokenToEth" (.response 0) (.scalar "$balance")
  unless reverse == (net,scale) do throw "inconsistent fee between quote directions"
  unless 256 ≤ net && net < scale && scale ≤ 65535 do
    throw "expected 256 ≤ net < scale ≤ 65535"
  return (net,scale)

-- Store the selected numbers as literals in this module. Importing
-- clients never re-read or re-parse the source when expanding a macro.
private def operands : Nat × Nat := by_elab
  let s := include_str "../../../examples/historical/Exchange.fem"
  match read LP.raw (s.toUTF8.data.toList.map UInt8.toNat) with
  | .error reason => Lean.throwError reason
  | .ok pair => return Lean.toExpr pair

macro "swapNet" : term => pure (Lean.Syntax.mkNumLit (toString operands.1))
macro "swapScale" : term => pure (Lean.Syntax.mkNumLit (toString operands.2))

end FormalEVM.DSL.SwapFee

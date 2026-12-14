import FormalEVM.DSL.TokenSource
import FormalEVM.DSL.Examples.Token

namespace TestTokenSource
open FormalEVM.DSL TokenSource
set_option maxRecDepth 64000
set_option maxHeartbeats 24000000

def full := include_str "../examples/tokens/OpenToken.fem"
def bytes (s : String) := s.toUTF8.data.toList.map UInt8.toNat
def params : Parameters := ⟨"OpenToken", "Open Token", "OPN", 18, 10^24⟩

-- The package checks Translation in the kernel on a literal byte list.
-- Here exercise the UTF-8 path and compare the same complete AST.
#guard (parse (bytes full)).toOption == some (model params)
example : model ⟨"Token","Formal Token","FMT",18,10^24⟩ = Examples.Token := by rfl

private def accepted (s : String) : Bool :=
  ((parse (bytes s)).bind profile).toOption == some params

#guard accepted "contract OpenToken is FixedToken {name=\"Open Token\" symbol=\"OPN\" decimals=18 supply=10^24}"
#guard accepted ((full.replace "src" "fromAccount").replace "move" "send")
#guard accepted ((full.replace "available >= value" "value <= available").replace "\n" "\r\n")

-- The parser retains precisely what was written even when the backend would
-- be able to synthesize a superficially similar contract with the same ABI.
private def different (fromText toText : String) : Bool :=
  let changed := full.replace fromText toText
  match parse (bytes changed) with
  | .ok c => c.abi == (model params).abi && c != model params && !(profile c).isOk
  | .error _ => false

#guard different "creator.balance = supply" "creator.balance = 0"
#guard different "emit Approval(owner, spender, value)" "emit Approval(spender, owner, value)"
#guard different "if value != 0" "if value != 1"
#guard different "move(owner, to, value)" "move(to, owner, value)"
#guard different "limit(owner, spender) -= value" "limit(owner, spender) += value"
#guard different "src.balance = ?" "src.balance = 0"
#guard different "require available >= value" "require available <= value"
#guard different "invariant sum(Account.balance) = supply" "invariant sum(Account.balance) = 1"

private def malformed (fromText toText : String) : Bool :=
  !(parse (bytes (full.replace fromText toText))).isOk

#guard malformed "src.balance = ?" "available = ?"
#guard malformed "let available" "let value"
#guard malformed "Account(msg.sender)" "Account(msg.origin)"
#guard malformed "Account(msg.sender)" "Account(unbound)"
#guard malformed "emit Transfer" "emit Unknown"
#guard malformed "emit Approval" "emit ERC20InvalidSender"
#guard malformed "name()" "name(address: Account)"
#guard malformed "creator.balance = supply" "creator.balance = true"
#guard !(parse (bytes (full ++ "\n#eval IO.println 123\n"))).isOk
#guard !(parse (bytes (full ++ "\nimport Lean\n"))).isOk
#guard !(parse (bytes (full ++ full))).isOk

end TestTokenSource

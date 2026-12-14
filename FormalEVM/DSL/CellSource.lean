import FormalEVM.DSL.BinarySource
import FormalEVM.DSL.Account

/- Single stored Nat, either shared or indexed by the caller. Only the declared
   state and parameter are visible to the arithmetic expression. -/
namespace FormalEVM.DSL.CellSource

private def valid (s : String) : Bool :=
  BinarySource.identifier s && !["state", "entity", "address", "Account", "view", "let",
    "msg", "require", "return"].contains s

private def dotted : List String → List String
  | a :: "." :: b :: rest => (a ++ "." ++ b) :: dotted rest
  | x :: rest => x :: dotted rest
  | [] => []

private def state : List String → Except String (Bool × String × List String)
  | "state" :: slot :: ":" :: "Nat" :: rest => .ok (false, slot, rest)
  | "entity" :: "Account" :: "(" :: "owner" :: ":" :: "address" :: ")" ::
      "{" :: slot :: ":" :: "Nat" :: "}" :: rest => .ok (true, slot, rest)
  | _ => .error "expected a Nat state variable or one Nat field on Account(owner: address)"

private def getter (slot : String) : Bool → List String → Except String (String × List String)
  | false, "external" :: "view" :: v :: "(" :: ")" :: "=" :: member :: rest => do
    unless member == slot do throw "getter must read the declared state variable"
    return (v, rest)
  | true, "external" :: "view" :: v :: "(" :: who :: ":" :: "Account" :: ")" ::
      "=" :: member :: rest => do
    unless valid who && member == who ++ "." ++ slot do throw "getter must read its Account argument"
    return (v, rest)
  | _, _ => .error "expected a view of the declared Nat"

private def receiver (slot arg : String) (tokens : List String) :
    Except String (String × String × List String) := do
  let "let" :: user :: "=" :: "Account" :: "(" :: "msg.sender" :: ")" :: rest := tokens
    | throw "expected let user = Account(msg.sender)"
  unless valid user && user != arg do throw "invalid caller binding or shadowed argument"
  return (user ++ "." ++ slot, user, rest)

private def tail (member n : String) : List String → Except String Bool
  | [dest, "=", value, "return", returned, "}", "}"] => do
    unless dest == member && value == n && returned == n do
      throw "expected to store and return the bound value"
    return false
  | "require" :: key :: "<=" :: "2" :: "^" :: "256" :: "-" :: "1" :: rest => do
    unless key == n do throw "range guard must apply to the bound value"
    if ← tail member n rest then throw "duplicate range guard"
    return true
  | _ => .error "expected optional require n <= 2^256 - 1, assignment and return"

def parse (raw : List Nat) : Except String Contract := do
  let (name, ts) ← BinarySource.header raw
  let (keyed, slot, ts) ← state (dotted ts)
  let (v, ts) ← getter slot keyed ts
  let "external" :: u :: "(" :: arg :: ":" :: "Nat" :: ")" :: "{" :: ts := ts
    | throw "expected an update with one Nat argument"
  unless [slot, v, u, arg].all valid && v != u && (keyed || slot != arg) do
    throw "invalid state or ABI names, duplicate method or shadowed state"
  let (member, binder, ts) ← if keyed then receiver slot arg ts else pure (slot, slot, ts)
  let "let" :: n :: "=" :: ts := ts | throw "expected let n = expression"
  unless valid n && n != arg && n != binder do throw "invalid or shadowed result binding"
  let (expr, ts) ← BinarySource.formula member arg ts
  let guard ← tail member n ts
  if keyed then
    return {name, fields := [slot], methods := [Account.getter slot v, Account.setter slot u expr guard]}
  return {name, scalars := [slot], methods := [Cell.getter slot v, Cell.setter slot u expr guard]}

structure Translation (raw : List Nat) (model : Contract) : Prop where
  decoded : (parse raw).toOption = some model

end FormalEVM.DSL.CellSource

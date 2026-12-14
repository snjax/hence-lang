import FormalEVM.DSL.Cell
import FormalEVM.Proof.Deployment
import FormalEVM.World.Surface

namespace FormalEVM.Proof.Account
open EVM

/-- The key is exactly the owning address, with the range [2^160,2^256)
    reserved for future fields. The access charge is per address. -/
def load (s : Storage.State) (key : Nat) := Storage.sloadCost (s.warm key)

def refused (s : Storage.State) (cost gas : Nat) : Storage.Outcome :=
  if gas < cost then (.exception,s) else (.done true [] (gas-cost),s)

def viewed (price key : Nat) (s : Storage.State) (gas : Nat) : Storage.Outcome :=
  if gas < price + load s key then (.exception,s)
  else (.done false (write 32 (s.current key)) (gas-(price+load s key)),s.touch key)

def writeResult (s : Storage.State) (e : Storage.Env) (prefixCost result gas : Nat) :
    Storage.Outcome :=
  let fee := Storage.sstoreCost true (e.original e.caller) (s.current e.caller) result
  if e.static || decide (gas < prefixCost + max 2301 (fee + 13)) then (.exception,s)
  else (.done false (write 32 result) (gas - (prefixCost + fee + 13)),s.store e e.caller result)

structure Prices where
  viewCost : Nat
  updateCost : Nat
  miss : Nat → Input → Nat
  short : Nat
  late : Bool
  /-- Optional price of a domain failure discharged before SLOAD. -/
  domain : Option (Fin 20001)

/-- Exact charges in the frame. Loading the sender’s slot warms it before SSTORE.
    An undefined value or a value outside the ABI range rejects before SSTORE. -/
def updateResult (price : Nat) (s : Storage.State) (e : Storage.Env) (fee gas : Nat)
    (value : Option Nat) : Storage.Outcome :=
  let cost := price + load s e.caller + fee
  match value with
  | none => refused s cost gas
  | some n => writeResult s e cost n gas

def evaluate (expr : DSL.Expr) (s : Storage.State) (e : Storage.Env) (i : Input) :=
  expr.output .uint {args := [s.current e.caller,read 32 (i.data.drop 4)]}

/-- Unguarded Nat writes check permission before converting the return
    value to uint256. A later failure rolls back the entire journal. -/
def pending (s : Storage.State) (e : Storage.Env) (pre n gas : Nat) (overflow : Bool) :
    Storage.Outcome :=
  let cost := Storage.sstoreCost true (e.original e.caller) (s.current e.caller) n
  let tail := if overflow then 18 else 26
  if e.static || decide (gas < pre + max 2301 (cost + tail)) then (.exception,s)
  else if overflow then (.done true [] (gas - (pre + cost + tail)),s)
  else (.done false (write 32 n) (gas - (pre + cost + tail)),s.store e e.caller n)

def delayed (price : Nat) (s : Storage.State) (e : Storage.Env) (fee gas : Nat)
    (value : Option Nat) (domain : Option (Fin 20001) := none) : Storage.Outcome :=
  let cost := price - 13 + load s e.caller + fee
  match value with
  | none => refused s ((domain.map Fin.val).getD cost) gas
  | some n => pending s e cost (n % modulus) gas (decide (modulus ≤ n))

def answer (prices : Prices) (s : Storage.State) (e : Storage.Env) (fee gas : Nat)
    (expr : DSL.Expr) (i : Input) : Storage.Outcome :=
  if prices.late then
    delayed prices.updateCost s e fee gas (expr.eval {args := [s.current e.caller,read 32 (i.data.drop 4)]}) prices.domain
  else updateResult prices.updateCost s e fee gas (evaluate expr s e i)

/-- Total over calldata and gas. No machine layout occurs in the classifier. -/
def receipt (prices : Prices) (r w : Nat) (expr : DSL.Expr) (fee : Nat) (i : Input) (e : Storage.Env)
    (gas : Nat) (s : Storage.State) : Storage.Outcome :=
  if read 4 i.data = w then
    if i.value = 0 ∧ 36 ≤ i.data.length then answer prices s e fee gas expr i
    else refused s prices.short gas
  else if i.value = 0 ∧ 36 ≤ i.data.length ∧ read 4 i.data = r ∧
      read 32 (i.data.drop 4) < 2^160 then viewed prices.viewCost (read 32 (i.data.drop 4)) s gas
  else refused s (prices.miss r i) gas

abbrev Exact (prices : Prices) (rt : Bytes) (viewName updateName : String) (expr : DSL.Expr) (fee : Nat) :=
  ∀ i e gas (s : Storage.State),
    (read 4 i.data = methodID (updateName ++ "(uint256)") →
      i.value = 0 ∧ 36 ≤ i.data.length → s.current e.caller < modulus) →
    Storage.run rt i e gas s =
      receipt prices (methodID (viewName ++ "(address)")) (methodID (updateName ++ "(uint256)")) expr fee i e gas s

end FormalEVM.Proof.Account

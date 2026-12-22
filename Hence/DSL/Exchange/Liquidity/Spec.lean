import Hence.DSL.Exchange.Program
import Hence.DSL.Service.Conjunction
import Hence.DSL.Exchange.Liquidity.Ledger
import Hence.DSL.Service.Semantics

/- Observable liquidity semantics. The functions below consume typed replies
   in order. A missing, surplus or wrong-kind reply has no interpretation.
   A revert, malformed return or false token result produces a failed frame,
   including the attempted calls but committing no local changes. -/
namespace Hence.DSL.Exchange.Full.Liquidity
open Service (Answer Invocation)

namespace Term

/-- Preserve the comparison written in the DSL. The common entry guard also
    requires a positive payment, so the effective minimum is at least one.
    A strict comparison against the largest word admits no payment. -/
structure Floor where
  strict : Bool
  amount : Nat
  deriving DecidableEq, Repr, Lean.ToExpr

def Floor.minimum (x : Floor) := if x.strict then x.amount + 1 else max 1 x.amount

/-- Infer the candidate from the pure prefix. The complete body is checked
    separately by the model and verified against the source program. -/
def Floor.read? (b : Service.Body) : Option Floor := do
  let .finish actions _ := b | none
  (actions.takeWhile Service.Conjunction.plain).findSome? fun
    | .rule ⟨[],.require (.le (.lit n) (.scalar "$value")) none⟩ none => some ⟨false,n⟩
    | .rule ⟨[],.require (.lt (.lit n) (.scalar "$value")) none⟩ none => some ⟨true,n⟩
    | _ => none

def Floor.select? (p : Service.Program) : Option Floor := do
  let entry ← p.method "addLiquidity"
  let .branch _ _ _ no := entry.body | none
  read? no

def defaultFloor : Floor := by_elab
  let some floor := Floor.select? program | throwError "missing seed threshold"
  return Lean.toExpr floor

end Term

-- Specialize both sides to the same numeral. The admission proof still
-- reads and checks all four bytes of the immediate in the actual runtime.
macro "seedMinimum" : term => pure (Lean.Syntax.mkNumLit (toString Term.defaultFloor.minimum))

abbrev Trace := List Service.Effect
abbrev Verdict := Option (Service.Outcome × State)

def stop (s : State) (rs : List Answer) (tr : Trace := []) (why : Failure := .empty) : Verdict :=
  if rs.isEmpty then some (⟨.failure why,tr⟩,s) else none

def ask (s : State) (rs : List Answer) (tr : Trace) (target : Nat)
    (sig : Signature) (args : List Nat) (k : Nat → List Answer → Trace → Verdict) : Verdict :=
  match rs with
  | .abi r :: rest =>
    let trace := tr ++ [.call (.abi target 0 sig args .abi .closed) (.abi r)]
    match r with
    | .returned n => if sig.output.fits n then k n rest trace else stop s rest trace
    | _ => stop s rest trace
  | _ => none

def send (s : State) (rs : List Answer) (tr : Trace) (caller eth : Nat)
    (k : List Answer → Trace → Verdict) : Verdict :=
  match rs with
  | .send ok data :: rest =>
    let trace := tr ++ [.call (.send caller eth) (.send ok data)]
    if ok then k rest trace else stop s rest trace
  | _ => none

def registry : Signature := ⟨"getExchange",[.address],.address,.view⟩
def balanceOf : Signature := ⟨"balanceOf",[.address],.uint,.view⟩
def transferFrom : Signature := ⟨"transferFrom",[.address,.address,.uint],.bool,.nonpayable⟩
def transfer : Signature := ⟨"transfer",[.address,.uint],.bool,.nonpayable⟩

/-- Keep checked intermediate products even when the quotient alone would fit. -/
def proportion (x y n d bonus : Nat) : Option (Nat × Nat) :=
  if 0 < n ∧ 0 < d ∧ n*x < 2^256 ∧ n*y < 2^256 ∧ n*x/d+bonus < 2^256 then
    some (n*x/d+bonus, n*y/d)
  else none

def collect (a : Ambient) (s : State) (caller tokens minted : Nat)
    (static : Bool) (rs : List Answer) (tr : Trace) : Verdict :=
  if static then stop s rs tr .staticViolation
  else ask s rs tr (token s) transferFrom [caller,a.self,tokens] fun ok rest calls =>
    if ok = 1 then
      if rest.isEmpty then
        some (⟨.success [minted],calls ++ [.log "AddLiquidity" [caller,a.value,tokens],
          .log "Transfer" [0,caller,minted]]⟩,LP.mint s caller minted)
      else none
    else stop s rest calls

def add (a : Ambient) (s : State) (caller minimum maximum deadline : Nat)
    (static : Bool) (rs : List Answer) : Verdict :=
  if a.timestamp < deadline ∧ 0 < maximum ∧ 0 < a.value then
    if 0 < LP.supply s then
      if 0 < minimum then
        ask s rs [] (token s) balanceOf [a.self] fun reserve rest tr =>
          match proportion reserve (LP.supply s) a.value (a.balance - a.value) 1 with
          | none => stop s rest tr
          | some (tokens,minted) =>
            if tokens ≤ maximum ∧ minimum ≤ minted ∧ LP.supply s + minted < 2^256 then
              collect a s caller tokens minted static rest tr
            else stop s rest tr
      else stop s rs
    else if factory s ≠ 0 ∧ token s ≠ 0 ∧ seedMinimum ≤ a.value then
      ask s rs [] (factory s) registry [token s] fun exchange rest tr =>
        if exchange = a.self then collect a s caller maximum a.balance static rest tr
        else stop s rest tr
    else stop s rs
  else stop s rs

def refund (s : State) (caller amount eth tokens : Nat) (static : Bool)
    (rs : List Answer) (tr : Trace) : Verdict :=
  if static then stop s rs tr .staticViolation
  else send s rs tr caller eth fun rest sent =>
    ask s rest sent (token s) transfer [caller,tokens] fun ok pending calls =>
      if ok = 1 then
        if pending.isEmpty then
          some (⟨.success [eth,tokens],calls ++ [.log "RemoveLiquidity" [caller,eth,tokens],
            .log "Transfer" [caller,0,amount]]⟩,LP.burn s caller amount)
        else none
      else stop s pending calls

def remove (a : Ambient) (s : State) (caller amount minETH minTokens deadline : Nat)
    (static : Bool) (rs : List Answer) : Verdict :=
  if a.value = 0 ∧ 0 < amount ∧ a.timestamp < deadline ∧ 0 < minETH ∧ 0 < minTokens ∧
      0 < LP.supply s then
    ask s rs [] (token s) balanceOf [a.self] fun reserve rest tr =>
      match proportion a.balance reserve amount (LP.supply s) 0 with
      | none => stop s rest tr
      | some (eth,tokens) =>
        if minETH ≤ eth ∧ minTokens ≤ tokens ∧ amount ≤ LP.balance s caller then
          refund s caller amount eth tokens static rest tr
        else stop s rest tr
  else stop s rs

end Hence.DSL.Exchange.Full.Liquidity

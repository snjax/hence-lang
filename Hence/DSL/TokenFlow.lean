import Hence.DSL.Semantics

namespace Hence.DSL.TokenFlow

/-- Only successful external frames commit their token effects. -/
def effects (out : Outcome) : List Effect :=
  match out.result with
  | .failure _ => []
  | .success _ => out.trace

/-- Quantify over all finite call sequences admitted by the specified contract,
    including failures, static calls, re-entry and arbitrary external replies. -/
inductive Runs (c : Contract) : State → List Effect → State → Prop
  | start (s : State) : Runs c s [] s
  | call {s t u : State} {name : String} {args : List Nat} {sender : Nat} {static locked : Bool}
      {rs : List Reply} {out : Outcome} {log : List Effect} :
      Runs c s log t → c.enter locked name {args,sender,read := t,static} rs out u →
      Runs c s (log ++ effects out) u

/-- Amount transferred into the pool by a successful certified transferFrom. -/
def debit (pool coin : Nat) : Effect → Nat
  | .call token method [_,to,n] (.certified "Token") .closed (.returned 1) =>
      if to = pool ∧ token = coin ∧ method = ⟨"transferFrom",[.address,.address,.uint],.bool,.nonpayable⟩
      then n else 0
  | _ => 0

/-- Amount paid out by a successful certified transfer. -/
def credit (coin : Nat) : Effect → Nat
  | .call token method [_,n] (.certified "Token") .closed (.returned 1) =>
      if token = coin ∧ method = ⟨"transfer",[.address,.uint],.bool,.nonpayable⟩ then n else 0
  | _ => 0

def loss (pool : Nat) (log : List Effect) (coin : Nat) : Prop :=
  (log.map (credit coin)).sum < (log.map (debit pool coin)).sum

/-- Once shares exist, any nonempty committed trace costs the callers at
    least one native unit of some token in aggregate. A property of one
    three-asset pool, independent of any trading algorithm or market prices. -/
def NoRoundTrip (contract : Contract) (pool a b c : Nat) : Prop :=
  ∀ (s t : State) (log : List Effect), Runs contract s log t →
    0 < s (.scalar "shares") → log ≠ [] →
    loss pool log a ∨ loss pool log b ∨ loss pool log c

end Hence.DSL.TokenFlow

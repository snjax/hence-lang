import Hence.Core.Tactic

/-! Goals for test_order.py, which puts more commands in front of them. That shifts the numbers in the names of all
variables. Each goal reports whether it was closed, and the work for it. -/
open Hence.EVM Hence.Core.Math Lean Elab Command
set_option linter.unusedVariables false
set_option maxRecDepth 10000
namespace Hence.Core.Tactic.Order

elab "measured " n:str c:command : command => do
  let old := (← get).messages
  modify ({· with messages := {}})
  let start ← IO.getNumHeartbeats
  withScope (fun s => {s with opts := Elab.async.set s.opts false}) <| elabCommand c
  let beats := (← IO.getNumHeartbeats) - start
  let new := (← get).messages
  modify ({· with messages := old})
  logInfo m!"order {n.getString.replace " " "-"} {if new.hasErrors then "open" else "proved"} {beats/1000}"

measured "sum" example (l r : Nat) (h : l+r ≤ 101) : r*l ≤ 2550 := by core_arith

measured "share" example (x y z a b c : Nat) (hx : x ≤ z) (hy : y < 2^200) (hz : 0 < z) (e : a = x*y/z) (f : b = a+c) (g : c < 2^200) :
  b < 2^201 := by core_arith

measured "words" example (c p v w7 w8 : Nat) (hc : c < modulus) (hp : p < modulus) (hv : v < modulus)
  (h7 : w7 = c*p % (modulus-1)) (h8 : w8 = c*p % modulus) (e : v = c*p)
  (h : ¬(((w7 + modulus - w8) % modulus + modulus - if w7 < w8 then 1 else 0) % modulus = 0 ∧ v ^^^ w8 = 0)) :
  False := by core_arith

measured "price" example (H I J u a b : Nat) (g : a*(I+1) < (b+1)*(H+1)) (h : b*(H+1) ≤ a*(I+1)) (e : I + (u+b) = J + u)
  (h1 : H < modulus) (h2 : I < modulus) (h3 : H + a < modulus) (h4 : J < modulus) (e1 : u + b ≤ J) (e2 : u ≤ I) :
  (H+1)*(J+1) ≤ (H+a+1)*(I+1) := by core_arith

measured "zero" example (a b c x : Nat) (h : ¬c*(a*b)*(c+(a+b)) = 0)
    (g : c*(a*b)*(c+(a+b)) < 1 + (2*(c*(a*(b*x))) + x*(x*(x*x)))) :
  0 < 2*(c*(a*b)) + 4*(x*(x*x)) := by core_arith

measured "cancel" example (a b c n x : Nat) (h : 0 < x) :
  (n + modulus*(x*(2*(c*(a*b)) - c*(a*b)*2)))/(x + modulus*(2*(c*(a*b)) - c*(a*b)*2)) = n/x := by core_arith

/-! The arithmetic of a withdrawal of Lender, where shares of a pool are taken out. -/

measured "pool" example (A S u o v w T : Nat) (_ : S ≤ modulus-1) (_ : u ≤ modulus-1) (_ : o ≤ S) (_ : A ≤ 10^27)
  (_ : S ≤ A) (_ : u+u*A < modulus+modulus*S) (_ : (u+u*A)/(1+S) ≤ modulus-1)
  (_ : A < (u+u*A)/(1+S) ∨ (1+S)*(1+(A+modulus-(u+u*A)/(1+S)))%modulus < (1+(S+modulus-u))*(1+A)%modulus ∨ A-(u+u*A)/(1+S) < S-u ∨ S < u ∨ w = 0)
  (_ : v = u*(A+1)/(S+1)) (_ : v < modulus) (_ : ¬w = 0) (_ : w ≤ 1) (_ : v ≤ A) (_ : u ≤ o) (_ : A ≤ 10^27+v)
  (_ : T ≤ A-v) (_ : S+(o-u) = T+o) (_ : o ≤ T+u) : False := by core_arith

measured "pool, facts and numbers in another order" example (T u o w A S v : Nat) (_ : S ≤ A) (_ : v < modulus) (_ : (u+u*A)/(1+S) ≤ modulus-1)
  (_ : u+u*A < modulus+modulus*S) (_ : A ≤ 10^27+v) (_ : S+(o-u) = T+o) (_ : o ≤ T+u) (_ : u ≤ modulus-1) (_ : o ≤ S)
  (_ : T ≤ A-v) (_ : ¬w = 0) (_ : A ≤ 10^27) (_ : v ≤ A)
  (_ : A < (u+u*A)/(1+S) ∨ (1+S)*(1+(A+modulus-(u+u*A)/(1+S)))%modulus < (1+(S+modulus-u))*(1+A)%modulus ∨ A-(u+u*A)/(1+S) < S-u ∨ S < u ∨ w = 0)
  (_ : u ≤ o) (_ : S ≤ modulus-1) (_ : w ≤ 1) (_ : v = u*(A+1)/(S+1)) : False := by core_arith

measured "false" example (x y z : Nat) (h : x ≤ z) (g : 0 < z) : x*y/z < y := by core_arith

end Hence.Core.Tactic.Order

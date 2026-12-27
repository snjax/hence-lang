import Hence.Core.Exec.Tactic

/-! Which facts the search for a condition reads first. A law can have many parts that need nothing but
the facts about their own numbers, while such a number is the result of a loop with all its facts behind it. -/
open Hence Hence.EVM Hence.Core Hence.Core.Math
open Lean Elab Tactic in
elab "search_arith" : tactic => do
  Hence.Core.Tactic.Undecided.enter
  Hence.Core.Verify.arith (← getMainGoal); replaceMainGoal []
set_option linter.unusedVariables false
set_option maxRecDepth 10000
section
variable (a b t e i j k x y z D A u v w r p q m c n d g o l : Nat) (_ : o < l) (_ : l < 2^64)
  (_ : 1 ≤ a) (_ : a < 10^6) (_ : 1 ≤ b) (_ : b < 10^6) (_ : 1 ≤ x) (_ : x ≤ 10^15) (_ : 1 ≤ y) (_ : y ≤ 10^15)
  (_ : 1 ≤ z) (_ : z ≤ 10^15) (_ : 1 ≤ D) (_ : D ≤ 2^56)
  (_ : A = if t < e then if a < b then a + (b-a)*(t/2)/(t+1) else a - (a-b)*(t/2)/(t+1) else b)
  (_ : u = if j = 0 then if i = 1 then x + k else x else if i = 0 then z + k else z)
  (_ : v = if j = 0 then if i = 2 then y + k else y else if j = 1 then if i = 2 then y + k else y else if i = 1 then x + k else x)
  (_ : w = u*v % modulus) (_ : w < modulus) (_ : r = A*w % modulus) (_ : r < modulus)
  (_ : p = 27*((3*A % modulus*((u+v) % modulus) % modulus + D) % modulus) % modulus*w % modulus) (_ : p < modulus)
  (_ : q = 81*r % modulus) (_ : q < modulus) (_ : m = q*D % modulus) (_ : m < modulus)
  (_ : c = D*D % modulus*(D*D % modulus) % modulus) (_ : c < modulus)
  (_ : d ≤ 2^112) (_ : Math.Top (Math.Convex.Below ⟨[1,p,q],m,c⟩) d) (_ : g = x*d % modulus) (_ : g < modulus)
include a b t e i j k x y z D A u v w r p q m c n d g o l
set_option maxHeartbeats 8000 in
-- With all that is behind `d` read first, each part takes 1/12 of the effort, and there are more than 12.
example : (n = 0 ∨ 0 < (1+d) % modulus) ∧
    (n = 0 ∨ (1+d) % modulus ≤ n ∨ n < 1+d) ∧
    (n = 0 ∨ 0 < n ∧ d < modulus) ∧
    (n = 0 ∨ d ≤ n ∨ n < d) ∧
    (n = 0 ∨ 1 ≤ (2+d) % modulus) ∧
    (n = 0 ∨ n ≤ d ∨ d < n) ∧
    (n = 0 ∨ d*2 < modulus) ∧
    (n = 0 ∨ 0 < (3+d) % modulus) ∧
    (n = 0 ∨ (3+d) % modulus ≤ n ∨ n < 3+d) ∧
    (n = 0 ∨ (d+4) % modulus = d+4) ∧
    (n = 0 ∨ d+5 < modulus) ∧
    (n = 0 ∨ 0 < d*3+1) ∧
    (n = 0 ∨ n ≤ d+1 ∨ d+1 < n) ∧
    (n = 0 ∨ (d+7) % modulus = 7+d) := by search_arith
-- Only a test of the sum bounds the amount `f`, and the test does not speak about `f` itself.
set_option maxHeartbeats 8000 in
example (f h : Nat) (_ : f < modulus) (_ : h < modulus)
    (_ : h = f+(x*y+y*z+z*x+a*x+b*y+a*z+b*x+a*y+b*z+x*x+y*y+z*z)) (_ : h ≤ 2^100) :
    f*a % modulus = f*a := by search_arith
end

/-! A branch that contradicts itself is left at once. Its condition may still stand behind a metavariable, as the
rule that opened the branch has left it. -/
open Lean Elab Tactic in
/-- Closes the goal if its branch is dead. The statement of the last fact is known only through a metavariable. -/
elab "dead_branch" : tactic => withMainContext do
  let some last := (← getLCtx).lastDecl | throwError "no fact"
  let stands ← Meta.mkFreshExprMVar (some (.sort 0))
  stands.mvarId!.assign last.type
  let g ← (← getMainGoal).assert `here stands last.toExpr
  let (_,g) ← g.intro1
  unless ← Hence.Core.Verify.dead? (← g.clear last.fvarId) do throwError "the branch is alive"
  replaceMainGoal []

example (a b : Nat) (_ : b < 7) (_ : ¬0 = a) (_ : a = 0) : False := by dead_branch
example (a b c : Nat) (_ : ¬(a < 5 ∧ ¬b = 0)) (_ : b = c+1) (_ : a < 3) : False := by dead_branch
-- Among many facts only those around the last one count, but `1 = 0` stands alone.
section
set_option hygiene false in
macro "many_facts" : tactic => `(tactic| iterate 70 (have : f 0 ≤ f 0 + g := Nat.le_add_right _ _; generalize f 0 + g = g at this))
example (f : Nat → Nat) (g : Nat) (last : 1 = 0) : False := by many_facts; have := last; dead_branch
end
/-- error: the branch is alive -/
#guard_msgs in
example (a b : Nat) (_ : b < 7) (_ : ¬0 = a) (_ : a = b) : False := by dead_branch

/-! An attempt consists of parts with limits of their own. -/
section
open Lean Meta Hence.Core.Tactic

/-- Works until its limit of heartbeats is reached. -/
def busy : MetaM Unit := do
  repeat
    discard <| mkAppM ``Nat.add #[mkNatLit 1,mkNatLit 2]
    Core.checkSystem "busy"

-- The parts of an attempt together get no more than the attempt, however many there are.
run_meta do
  let start ← IO.getNumHeartbeats
  let ended ← withTheReader Core.Context ({· with maxHeartbeats := 2000*1000}) <| withCurrHeartbeats <|
    tryCatchRuntimeEx (do for _ in [0:10] do discard <| limited 1500 busy
                          return false) fun e => return !e.isInterrupt
  let spent := ((← IO.getNumHeartbeats) - start) / 1000
  unless ended && spent < 2300 do throwError "ten parts of an attempt with 2000 took {spent}, noticed: {ended}"
end

/-! The form of a condition in the hints with numbers to calculate, such as `1000 + 2^256 - fee`. It is unfolded in the same step in
which the numbers are added. Lean's own rules calculate without a proof, and the kernel then counts to 2^256. -/
section
open Hence.Core.Tactic
example (x : Nat) (f : Nat → Nat) : f (Exec.Num.den [x] 0 (.op .sub (.op .add (.lit 1000) (.lit 115792089237316195423570985008687907853269984665640564039457584007913129639936)) (.arg 0))) = f (115792089237316195423570985008687907853269984665640564039457584007913129640936 - x) := by simp only [Exec.Num.den,Exec.NumOp.eval,-Nat.reduceAdd,statedAdd,List.getElem?_cons_zero,Option.getD_some]
example (x : Nat) (f : Nat → Nat) : f (Exec.Num.den [x] 0 (.op .sub (.op .sub (.lit 231584178474632390847141970017375815706539969331281128078915168015826259279872) (.lit 1000)) (.arg 0))) = f (231584178474632390847141970017375815706539969331281128078915168015826259278872 - x) := by simp only [Exec.Num.den,Exec.NumOp.eval,-Nat.reduceSub,statedSub,List.getElem?_cons_zero,Option.getD_some]
example (x : Nat) (f : Nat → Nat) : f (Exec.Num.den [x] 0 (.op .sub (.op .mul (.lit 1000) (.lit 115792089237316195423570985008687907853269984665640564039457584007913129639936)) (.arg 0))) = f (115792089237316195423570985008687907853269984665640564039457584007913129639936000 - x) := by simp only [Exec.Num.den,Exec.NumOp.eval,-Nat.reduceMul,statedMul,List.getElem?_cons_zero,Option.getD_some]
end

-- A strict bound on the product rules out equality in the non-strict subtraction guard.
example (x b n : Nat) (test : Halving.Inv (fun t => t ≤ b ∧ t*t < (b-t)*x) 1024 n (n+1)) :
    IsMin (fun t => b*x ≤ t*t+t*x) (n+1) := by search_arith

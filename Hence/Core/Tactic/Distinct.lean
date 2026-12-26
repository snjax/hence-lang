import Lean

/-!
`simp` finds that `0` and `10^18 * (n + 1)` are different numbers, but its proof compares their constructors. For that the
kernel writes the product as a successor, one step for each unit of the constant, and such a step keeps its memory. A short
contract that divides by such a product took all of the machine. Here the proof is the sign of sums, products and powers.
-/
namespace Hence.Core.Tactic
open Lean Meta

private theorem literal {n : Nat} (h : Nat.ble 1 n = true) : 0 < n := Nat.le_of_ble_eq_true h

/-- A proof of `0 < e` that follows the operations of `e` and stops at each other term. -/
partial def aboveZero? (e : Expr) : MetaM (Option Expr) := do
  if let some n := e.nat? <|> e.rawNatLit? then
    if n == 0 then return none
    return some <| mkApp2 (.const ``literal []) e (← mkEqRefl (.const ``Bool.true []))
  match e.consumeMData.getAppFnArgs with
  | (``HAdd.hAdd,#[_,_,_,_,a,b]) =>
    if let some h ← aboveZero? b then return some (← mkAppOptM ``Nat.add_pos_right #[b,a,h])
    let some h ← aboveZero? a | return none
    return some (← mkAppM ``Nat.add_pos_left #[h,b])
  | (``HMul.hMul,#[_,_,_,_,a,b]) =>
    let some h ← aboveZero? a | return none
    let some k ← aboveZero? b | return none
    return some (← mkAppM ``Nat.mul_pos #[h,k])
  | (``HPow.hPow,#[_,_,_,_,a,n]) =>
    let some h ← aboveZero? a | return none
    return some (← mkAppOptM ``Nat.pow_pos #[a,n,h])
  | (``Nat.succ,#[a]) => return some (mkApp (.const ``Nat.succ_pos []) a)
  | _ => return none

private theorem zero_eq {a : Nat} (h : 0 < a) : (0 = a) = False := eq_false (Nat.ne_of_lt h)
private theorem eq_zero {a : Nat} (h : 0 < a) : (a = 0) = False := eq_false (Nat.ne_of_gt h)

private def zero (e : Expr) : Bool := (e.nat? <|> e.rawNatLit?) == some 0

/-- Two different constructors are not equal. For numbers this is a sign, see above, and never the kernel's own comparison. -/
simproc_decl distinct (_ = _) := fun e => do
  let_expr Eq t a b ← e | return .continue
  unless t.isConstOf ``Nat do return ← reduceCtorEq e
  if zero a then if let some h ← aboveZero? b then return .done {expr := .const ``False [], proof? := mkApp2 (.const ``zero_eq []) b h}
  if zero b then if let some h ← aboveZero? a then return .done {expr := .const ``False [], proof? := mkApp2 (.const ``eq_zero []) a h}
  return .continue

private def offset? (e : Expr) : Option (Expr × Expr × Nat) := do
  let (``HAdd.hAdd,#[t,_,_,_,x,k]) := e.consumeMData.getAppFnArgs | none
  guard (t.isConstOf ``Nat)
  return (x,k,← k.nat? <|> k.rawNatLit?)

/-- `x+k+l` as `x+n`, with the proof. It takes any number of numbers. -/
partial def joined? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let some (y,l,m) := offset? e | return none
  let before ← joined? y
  let y' := (before.map (·.1)).getD y
  let some (x,k,n) := offset? y' | return none
  let e' := mkNatAdd x (mkNatLit (n+m))
  let h ← mkExpectedTypeHint (mkApp3 (.const ``Nat.add_assoc []) x k l) (mkNatEq (mkNatAdd y' l) e')
  let some (_,b) := before | return some (e',h)
  return some (e',← mkEqTrans (← mkCongrArg (.lam `z (mkConst ``Nat) (mkNatAdd (.bvar 0) l) .default) b) h)

private theorem same_sub (a b k : Nat) : (a+k) - (b+k) = a - b := Nat.add_sub_add_right a k b
private theorem same_le (a b k : Nat) : (a+k ≤ b+k) = (a ≤ b) := propext (Nat.add_le_add_iff_right ..)
private theorem same_eq (a b k : Nat) : (a+k = b+k) = (a = b) := propext Nat.add_right_cancel_iff
private theorem same_beq (a b k : Nat) : (a+k == b+k) = (a == b) := by
  rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq,same_eq]
private theorem same_bne (a b k : Nat) : (a+k != b+k) = (a != b) := by simp only [bne,same_beq]
private theorem rest_sub (a k : Nat) : a + k - k = a := Nat.add_sub_cancel ..

/-- Lean's rules for two sides with a number each read `x+k+l` as `x+(k+l)` and leave it to the kernel to see that this
is the same. The kernel counts `l` down to zero, and with a number near 2^256 it reports a deep recursion after a while. Here
the step is a theorem, and the rule sees one number on each side. Its result is the same as before. If both numbers are the
same, Lean writes `y` for `y+(k-k)`. When `y` is a sum itself, the kernel compares the two part by part and counts to a
factor inside of `y`. That step is the theorem `same`. -/
private def counted (rule : Simp.Simproc) (same : Name) : Simp.Simproc := fun e => do
  let .app (.app f a) b := e | rule e
  let (a',b') := (← joined? a,← joined? b)
  let once (a b : Expr) : Option Simp.Result := do
    let (x,k,n) ← offset? a
    if same == ``same_sub && (b.nat? <|> b.rawNatLit?) == some n then return {expr := x, proof? := mkApp2 (.const ``rest_sub []) x k}
    let (y,_,m) ← offset? b
    guard (n == m)
    return {expr := mkApp2 f x y, proof? := mkApp3 (.const same []) x y k}
  if a'.isNone && b'.isNone then
    if let some r := once a b then return .visit r
    return ← rule e
  let side (x : Expr) (r : Option (Expr × Expr)) : Simp.Result := r.elim {expr := x} fun (y,h) => {expr := y, proof? := h}
  let (a,b) := (side a a',side b b')
  let r ← Simp.mkCongr (← Simp.mkCongr {expr := f} a) b
  if let some s := once a.expr b.expr then return .visit (← r.mkEqTrans s)
  match ← rule r.expr with
  | .done s => return .done (← r.mkEqTrans s)
  | .visit s => return .visit (← r.mkEqTrans s)
  | .continue (some s) => return .continue (some (← r.mkEqTrans s))
  | .continue none => return .continue

simproc_decl countedSub ((_ - _ : Nat)) := counted Nat.reduceSubDiff ``same_sub
simproc_decl countedLe ((_ : Nat) ≤ _) := counted Nat.reduceLeDiff ``same_le
simproc_decl countedEq ((_ : Nat) = _) := counted Nat.reduceEqDiff ``same_eq
simproc_decl countedBeq ((_ : Nat) == _) := counted Nat.reduceBeqDiff ``same_beq
simproc_decl countedBne ((_ : Nat) != _) := counted Nat.reduceBneDiff ``same_bne

/-- Lean adds two numbers without a proof. If a definition is unfolded in the same step, as in a condition of the hints
that contains `1000 + 2^256 - fee`, the kernel has to see both at once and counts. With a proof of its own for the
number it sees the unfolded sum first. Small numbers stay as they are, the kernel is quick with them. -/
private def stated (rule : Simp.DSimproc) : Simp.Simproc := fun e => do
  let with_ (r : Expr) : SimpM Simp.Result := do
    unless (r.nat? <|> r.rawNatLit?).any (2^32 ≤ ·) do return {expr := r}
    return {expr := r, proof? := ← mkExpectedTypeHint (← mkEqRefl r) (mkNatEq e r)}
  match ← rule e with
  | .done r => return .done (← with_ r)
  | .visit r => return .visit (← with_ r)
  | .continue r => return .continue (← r.mapM with_)

simproc_decl statedAdd ((_ + _ : Nat)) := stated Nat.reduceAdd
simproc_decl statedSub ((_ - _ : Nat)) := stated Nat.reduceSub
simproc_decl statedMul ((_ * _ : Nat)) := stated Nat.reduceMul

theorem pow_next (b n : Nat) : b^(1+n) = b*b^n := by rw [Nat.add_comm,Nat.pow_succ,Nat.mul_comm]
theorem pow_next' (b n : Nat) : b^(n+1) = b*b^n := by rw [Nat.pow_succ,Nat.mul_comm]

/-- `b^(n+1)` is `b*b^n`, as after a round of a loop that counts an exponent up. As a rule for the simplifier it would also
take `x^5` apart, since a number is one more than another one. -/
simproc_decl powNext ((_ ^ _ : Nat)) := fun e => do
  let (``HPow.hPow,#[_,_,_,_,b,m]) := e.getAppFnArgs | return .continue
  let (``HAdd.hAdd,#[_,_,_,_,x,y]) := m.getAppFnArgs | return .continue
  let next (n : Expr) (rule : Name) : Simp.Step := .visit {expr := mkNatMul b (.app e.appFn! n), proof? := mkApp2 (mkConst rule) b n}
  let one (e : Expr) : Bool := e.nat? == some 1
  if one y && x.nat?.isNone then return next x ``pow_next'
  if one x && y.nat?.isNone then return next y ``pow_next
  return .continue

/-- The simplification procedures of Lean, with `distinct` for constructors and with sums of numbers that the kernel need not count. -/
def simprocs : CoreM Simprocs := do
  let mut s := (← Simp.getSimprocs).erase ``reduceCtorEq
  for (old,new) in [(``Nat.reduceSubDiff,``countedSub),(``Nat.reduceLeDiff,``countedLe),(``Nat.reduceEqDiff,``countedEq),
      (``Nat.reduceBeqDiff,``countedBeq),(``Nat.reduceBneDiff,``countedBne),
      (``Nat.reduceAdd,``statedAdd),(``Nat.reduceSub,``statedSub),(``Nat.reduceMul,``statedMul)] do
    s ← (s.erase old).add new true
  s ← s.add ``powNext true
  s.add ``distinct true

end Hence.Core.Tactic

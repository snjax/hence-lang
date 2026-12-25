import Hence.Core.Tactic.Canonical

/-! Division of a number in limbs by one unknown word, digit by digit. -/
namespace Hence.Core.Tactic
open Lean Meta

/-- The next digit of `X/D`: the step before has left `X/m % D`. -/
theorem next_digit {m D X p x : Nat} (hx : x = m*(p%D) + X%m) (hX : X/m = p) : x/D = X/D%m := by
  rw [hx,← hX,Nat.add_comm,← Nat.mod_mul]
  exact Nat.mod_mul_left_div_self ..

/-- The same if the rest is written as a difference. -/
theorem next_digit' {m K K' D X T x s : Nat} (hx : x = m*(T/K - s) + X%m) (hs : s = T/K'*D) (hK : K' = K*D)
    (hX : X/m = T/K) : x/D = X/D%m := by
  refine next_digit (hx.trans ?_) hX
  rw [hs,hK,← Nat.div_div_eq_div_mul,Nat.mul_comm _ D,← Nat.mod_def]

/-- What the last step leaves is the remainder of the whole number. -/
theorem last_digit {m D X p x : Nat} (hx : x = m*(p%D) + X%m) (hX : X/m = p) : x%D = X%D := by
  rw [hx,← hX,Nat.add_mod,Nat.mul_mod,Nat.mod_mod,← Nat.mul_mod,← Nat.add_mod,Nat.div_add_mod]

theorem quotient_part {T T' K K' m : Nat} (hT : T' = T) (h : K' = K*m) : T'/K' = T/K/m := by
  rw [hT,h,Nat.div_div_eq_div_mul]

theorem order_digit {a b u : Nat} (h : a = u) : b+a = u+b ∧ a+b = u+b := by subst h; exact ⟨Nat.add_comm .., rfl⟩

/-- Two neighbouring parts of a quotient meet again. -/
theorem digits_meet {T D D' m w e r : Nat} (hD : D' = D*m) (hw : w = T/D'*m) (he : e = T/D%m + w + r) : e = T/D + r := by
  rw [he,hw,hD,← Nat.div_div_eq_div_mul,Nat.mul_comm _ m,Nat.mod_add_div]

/-- `K = a*b` for polynomials. -/
def productIs (K a b : Expr) : M (Option Expr) := do
  let t := mkNatMul a b
  if let (some n,some i,some j) := (lit? K,lit? a,lit? b) then
    if n = i*j then return some (← mkExpectedTypeHint (← mkEqRefl K) (mkNatEq K t)) else return none
  Mono.equal? K t

/-- `X/m = p` for a quotient `p`. The code may write the number of `X` in another way there, such as `b*a` for `a*b`. -/
private def highOf (X m p : Expr) : M (Option Expr) := do
  let q := mkNatDiv X m
  if q == p then return some (← mkEqRefl q)
  let some (T',K') := bin? p ``HDiv.hDiv | return none
  let same (T : Expr) : M (Option Expr) := if T' == T then some <$> mkEqRefl T else Mono.equal? T' T
  if K' == m then
    let some h ← same X | return none
    let half := .lam `n (mkConst ``Nat) (mkNatDiv (.bvar 0) m) .default
    return some (← mkEqSymm (← mkExpectedTypeHint (← mkCongrArg half h) (mkNatEq p q)))
  let some (T,K) := bin? X ``HDiv.hDiv | return none
  let some h ← productIs K' K m | return none
  let some hT ← same T | return none
  return some (← mkEqSymm (← mkAppOptM ``quotient_part #[T,T',K,K',m,hT,h]))

/-- `x/d` as a digit of a longer quotient, or `x%d` as the remainder of the longer number. -/
def digit? (x d : Expr) (rest := false) : M (Option Simp.Result) := do
  if (lit? d).isSome then return none
  let some (a,b) := bin? x ``HAdd.hAdd | return none
  for (y,z,turned) in [(a,b,false),(b,a,true)] do
    let some (X,m) := bin? z ``HMod.hMod | continue
    let some (u,v) := bin? y ``HMul.hMul | continue
    let some (w,back) := if u == m then some (v,false) else if v == m then some (u,true) else none | continue
    unless (lit? m).any (0 < ·) do continue
    let mut hx ← if back then pure (mkAppN (mkConst ``Nat.mul_comm) #[u,v]) else mkEqRefl y
    hx := mkAppN (mkConst ``order_digit) #[y,z,mkNatMul m w,hx]
    hx ← if turned then mkAppM ``And.left #[hx] else mkAppM ``And.right #[hx]
    let r := mkNatMod (mkNatDiv X d) m
    if let some (p,D) := bin? w ``HMod.hMod then
      unless D == d do continue
      let some hX ← highOf X m p | continue
      if rest then return some {expr := mkNatMod X d, proof? := ← mkAppM ``last_digit #[hx,hX]}
      return some {expr := r, proof? := ← mkAppM ``next_digit #[hx,hX]}
    if rest then continue
    let some (p,s) := bin? w ``HSub.hSub | continue
    let some (T,K) := bin? p ``HDiv.hDiv | continue
    let some hX ← highOf X m p | continue
    for q in (heads (fun e => (bin? e ``HDiv.hDiv).isSome) s).toArray do
      let some (U,K') := bin? q ``HDiv.hDiv | continue
      let some same ← (if U == T then some <$> mkEqRefl T else Mono.equal? U T) | continue
      let some hK ← productIs K' K d | continue
      let some hs ← Mono.equal? s (mkNatMul q d) | continue
      let F := .lam `n (mkConst ``Nat) (mkNatMul (mkNatDiv (.bvar 0) K') d) .default
      let hs ← mkEqTrans hs (← mkExpectedTypeHint (← mkCongrArg F same) (mkNatEq (mkNatMul q d) (mkNatMul (mkNatDiv T K') d)))
      return some {expr := r, proof? := ← mkAppM ``next_digit' #[hx,hs,hK,hX]}
  return none

/-- The proof of `q = A/m` for the quotient `A = T/K`, whose parts have the form `T/(K*m)`. One of `K` and `m` is
unknown, and the dividend may be written in another way. -/
def quotientPart? (q A m : Expr) : M (Option Expr) := do
  let (some (T,K),some (T',K')) := (bin? A ``HDiv.hDiv,bin? q ``HDiv.hDiv) | return none
  if (lit? K').isSome || (lit? K).isSome && (lit? m).isSome then return none
  let some h ← productIs K' K m | return none
  let some hT ← if T' == T then some <$> mkEqRefl T else Mono.equal? T' T | return none
  return some (← mkAppOptM ``quotient_part #[T,T',K,K',m,hT,h])

theorem quotient_part_lt {T K K' c m n : Nat} (h : K' = K*c) (hc : 0 < c) (e : Nat.beq (c*m) n = true)
    (lt : T/K < n) : T/K' < m := by
  rw [h,← Nat.div_div_eq_div_mul,Nat.div_lt_iff_lt_mul hc,Nat.mul_comm,Nat.eq_of_beq_eq_true e]; exact lt

/-- `e` with every literal factor divided by `c`. -/
private partial def without? (c : Nat) (e : Expr) : Option Expr :=
  match lit? e with
  | some n => if n % c = 0 then some (mkNatLit (n/c)) else none
  | none =>
    match bin? e ``HMul.hMul, bin? e ``HAdd.hAdd, bin? e ``HSub.hSub with
    | some (a,b), _, _ => match without? c a with
      | some a' => some (if lit? a' == some 1 then b else mkNatMul a' b)
      | none => (without? c b).map fun b' => if lit? b' == some 1 then a else mkNatMul a b'
    | _, some (a,b), _ => return mkNatAdd (← without? c a) (← without? c b)
    | _, _, some (a,b) => return mkNatSub (← without? c a) (← without? c b)
    | _, _, _ => none

/-- The unknown number `K` and the power `c` of `N` with `D = K*c`, and the proof. -/
private def withoutPower? (N : Nat) (D : Expr) : M (Option (Expr × Nat × Expr)) := do
  if (lit? D).isSome || N < 2 then return none
  let mut (K,c) := (D,1)
  repeat
    let some K' := without? N K | break
    K := K'; c := c*N
  if c = 1 then return none
  let some h ← productIs D K (mkNatLit c) | return none
  return some (K,c,h)

theorem quotient_vanishes {T K D c : Nat} (h : D = K*c) (lt : T/K < c) : T/D = 0 := by
  rw [h,← Nat.div_div_eq_div_mul]; exact Nat.div_eq_of_lt lt

/-- `T/(K*c) = 0` for a power `c` of `2^256`, if the whole quotient `T/K` by the unknown number `K` is below `c`: a
quotient that fits its words has nothing above them. -/
def quotientVanishes? (below : Expr → Expr → M (Option Expr)) (T D : Expr) : M (Option Expr) := do
  let some (K,c,h) ← withoutPower? EVM.modulus D | return none
  let some lt ← below (mkNatDiv T K) (mkNatLit c) | return none
  return some (mkAppN (mkConst ``quotient_vanishes) #[T,K,D,mkNatLit c,h,lt])

/-- `T/(K*c) < m` from a bound for the whole quotient `T/K` by the unknown number `K`, where `c` is a power
of `m`: the upper part of a quotient that fits its words is a word. -/
def quotientPartUnder? (below : Expr → Expr → M (Option Expr)) (x m : Expr) : M (Option Expr) := do
  let some (T,D) := bin? x ``HDiv.hDiv | return none
  let some N := lit? m | return none
  let some (K,c,h) ← withoutPower? N D | return none
  let whole := mkNatLit (c*N)
  let some lt ← below (mkNatDiv T K) whole | return none
  let yes := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let pos := mkApp3 (mkConst ``lit_lt) (mkNatLit 0) (mkNatLit c) yes
  return some (mkAppN (mkConst ``quotient_part_lt) #[T,K,D,mkNatLit c,m,whole,h,pos,yes,lt])

private partial def summands (e : Expr) : Array Expr :=
  match bin? e ``HAdd.hAdd with
  | some (a,b) => summands a ++ summands b
  | none => #[e]

/-- `T/D%m + T/(D*m)*m` is `T/D` for an unknown `D`. -/
def digits? (e : Expr) : M (Option Simp.Result) := do
  let S := summands e
  for i in [0:S.size] do
    let some (V,m) := bin? S[i]! ``HMod.hMod | continue
    let some (T,D) := bin? V ``HDiv.hDiv | continue
    unless (lit? D).isNone && (lit? m).any (0 < ·) do continue
    for j in [0:S.size] do
      let some (a,b) := bin? S[j]! ``HMul.hMul | continue
      let some q := if a == m then some b else if b == m then some a else none | continue
      let some (T',D') := bin? q ``HDiv.hDiv | continue
      unless T == T' do continue
      let some hD ← productIs D' D m | continue
      let some hw ← Mono.equal? S[j]! (mkNatMul q m) | continue
      let rest := (S.zipIdx.filter fun (_,k) => k != i && k != j).map (·.1)
      let r := rest.foldl mkNatAdd (mkNatLit 0)
      let some he ← Mono.equal? e (mkNatAdd (mkNatAdd S[i]! S[j]!) r) | continue
      let pf ← mkAppM ``digits_meet #[hD,hw,he]
      if !rest.isEmpty then return some {expr := mkNatAdd V r, proof? := pf}
      -- Nothing else is in the sum, so the theorem gives `V+0`. Without this step the kernel would have to see
      -- that it is `V`. It unfolds the quotient first and then counts down from a number in it, such as `10^27`.
      return some {expr := V, proof? := ← mkEqTrans pf (mkApp (mkConst ``Nat.add_zero) V)}
  return none

theorem digit_whole {T D K m : Nat} (h : T+1 ≤ K) (hK : K = D*m) : T/D%m = T/D :=
  Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq h hK))

/-- `T/D%m` is the whole quotient if `T < D*m` is known. -/
def lastDigit? (x m : Expr) : M (Option Simp.Result) := do
  let some (T,D) := bin? x ``HDiv.hDiv | return none
  unless (lit? D).isNone do return none
  for (K,h) in (← get).above.getD (mkNatAdd T (mkNatLit 1)) #[] do
    let some hK ← productIs K D m | continue
    return some {expr := x, proof? := ← mkAppM ``digit_whole #[h,hK]}
  return none

end Hence.Core.Tactic

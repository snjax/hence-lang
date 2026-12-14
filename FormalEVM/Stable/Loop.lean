import FormalEVM.Stable.LoopPaths

namespace FormalEVM.Stable
open EVM

/-- Every segment records the exact cost of an actual instruction path.
    The path may depend on the quote and on the speculative hint. -/
structure ArithmeticContext where
  i : Input
  e : Storage.Env
  s : Storage.State
  m : Bytes

def ArithmeticPath (c : ArithmeticContext) (pc : Nat) (stk : List Nat) (dst : Nat) (out : List Nat) :=
  ∃ gas, Storage.Plain code c.i c.e ⟨pc,stk,c.m⟩ c.s gas ⟨dst,out,c.m⟩ c.s

namespace ArithmeticPath
variable {c : ArithmeticContext} {pc through dst gas : Nat} {stk mid out : List Nat}
theorem trans (a : ArithmeticPath c pc stk through mid) (b : ArithmeticPath c through mid dst out) :
    ArithmeticPath c pc stk dst out := by
  obtain ⟨_,left⟩ := a
  obtain ⟨_,right⟩ := b
  exact ⟨_,Storage.join left right⟩

theorem via (a : Storage.Plain code c.i c.e ⟨pc,stk,c.m⟩ c.s gas ⟨through,mid,c.m⟩ c.s)
    (b : ArithmeticPath c through mid dst out) : ArithmeticPath c pc stk dst out :=
  trans ⟨_,a⟩ b
end ArithmeticPath

namespace Loop
variable {c : ArithmeticContext} {test dest root bound : Nat}

structure Correct (c : ArithmeticContext) (test dest root bound : Nat) : Prop where
  range : 0 < root ∧ root ≤ bound
  limit : 2*bound < modulus
  check : test ∈ jumpdests code
  returnTo : dest ∈ jumpdests code
  decideAt : ∀ t hi lo tries, 0 < t → t < bound →
    ArithmeticPath c test [t,hi,lo,tries,test,dest] 1603 [flag (root ≤ t),t,hi,lo,tries,test,dest]

private theorem sub {x y : Nat} (ok : y ≤ x) (top : x < modulus) :
    (x+modulus-y)%modulus = x-y := by
  rw [show x+modulus-y = x-y+modulus by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

/-- A fresh bracket either goes to bisection directly or consumes a neighbouring trial. -/
private def Continue (c : ArithmeticContext) (hi lo t tries test dest root : Nat) : Prop :=
  if tries = 0 then ArithmeticPath c 1344 [hi,lo,tries,test,dest] dest [root]
  else ArithmeticPath c 1637 [t,hi,lo,tries,test,dest] dest [root]

/-- For any suggested probe strictly inside the current bracket, one evaluation
    preserves the least root, shrinks the bracket, and suggests a neighbour. -/
private theorem trial (h : Correct c test dest root bound)
    (hi lo t tries : Nat) (l : lo < root) (r : root ≤ hi) (u : hi ≤ bound)
    (a : lo < t) (b : t < hi)
    (smaller : ∀ hi' lo' t' tries', lo' < root → root ≤ hi' → hi' ≤ bound →
      lo' ≤ t' → t' ≤ hi' → hi'-lo' < hi-lo →
      Continue c hi' lo' t' tries' test dest root) :
    ArithmeticPath c 1362 [t,hi,lo,tries,test,dest] dest [root] := by
  refine ArithmeticPath.via (execute c.i c.e c.s _ _ _ _ _ _ c.m h.check) ?_
  refine (h.decideAt t hi lo tries (by omega) (by omega)).trans ?_
  have lim := h.limit
  by_cases yes : root ≤ t
  · rw [show flag (root ≤ t) = 1 by simp [flag,yes]]
    refine ArithmeticPath.via (result c.i c.e c.s _ _ _ _ _ _ _ c.m) ?_
    have p := upper c.i c.e c.s t hi lo tries test dest c.m
    have tail := smaller t lo (t-1) tries l yes (by omega) (by omega) (by omega) (by omega)
    unfold Continue at tail
    by_cases empty : tries = 0
    · rw [ite_eq_left empty] at p tail
      exact ArithmeticPath.via p tail
    rw [ite_eq_right empty] at p tail
    have q := upperNext c.i c.e c.s t lo tries test dest c.m
    rw [sub (by omega) (by omega)] at q
    exact ArithmeticPath.via p (ArithmeticPath.via q tail)
  · rw [show flag (root ≤ t) = 0 by simp [flag,yes]]
    refine ArithmeticPath.via (result c.i c.e c.s _ _ _ _ _ _ _ c.m) ?_
    have p := lower c.i c.e c.s t hi lo tries test dest c.m
    have tail := smaller hi t (1+t) tries (by omega) r u (by omega) (by omega) (by omega)
    unfold Continue at tail
    by_cases empty : tries = 0
    · rw [ite_eq_left empty] at p tail
      exact ArithmeticPath.via p tail
    rw [ite_eq_right empty] at p tail
    have q := lowerNext c.i c.e c.s hi t tries test dest c.m
    rw [Nat.mod_eq_of_lt (show 1+t < modulus by omega)] at q
    exact ArithmeticPath.via p (ArithmeticPath.via q tail)

private theorem bisect (h : Correct c test dest root bound) (hi lo tries : Nat)
    (l : lo < root) (r : root ≤ hi) (u : hi ≤ bound)
    (go : ∀ t, lo < t → t < hi → ArithmeticPath c 1362 [t,hi,lo,tries,test,dest] dest [root]) :
    ArithmeticPath c 1344 [hi,lo,tries,test,dest] dest [root] := by
  have lim := h.limit
  have p := testRange c.i c.e c.s hi lo tries test dest c.m
  rw [sub (by omega) (by omega)] at p
  by_cases done : hi-lo ≤ 1
  · rw [show flag (hi-lo > 1) = 0 by simp [flag,Nat.not_lt_of_ge done],ite_eq_left (by decide)] at p
    have eq : hi = root := by omega
    subst hi
    exact ArithmeticPath.via p ⟨_,finish c.i c.e c.s _ _ _ _ _ c.m h.returnTo⟩
  · rw [show flag (hi-lo > 1) = 1 by simp [flag,show hi-lo > 1 by omega],
      ite_eq_right (by decide)] at p
    have mid := midpoint c.i c.e c.s hi lo tries test dest c.m
    rw [Nat.mod_eq_of_lt (show hi+lo < modulus by omega),Nat.shiftRight_eq_div_pow] at mid
    exact ArithmeticPath.via p (ArithmeticPath.via mid (go _ (by omega) (by omega)))

private theorem resume (h : Correct c test dest root bound)
    (hi lo t tries : Nat) (l : lo < root) (r : root ≤ hi) (u : hi ≤ bound)
    (a : lo ≤ t) (b : t ≤ hi)
    (go : ∀ x n, lo < x → x < hi → ArithmeticPath c 1362 [x,hi,lo,n,test,dest] dest [root]) :
    Continue c hi lo t tries test dest root := by
  have skip : ∀ n, ArithmeticPath c 1342 [t,hi,lo,n,test,dest] dest [root] :=
    fun n => ArithmeticPath.via (drop c.i c.e c.s _ _ _ _ _ _ c.m)
      (bisect h hi lo n l r u (fun x => go x n))
  unfold Continue
  by_cases empty : tries = 0
  · rw [ite_eq_left empty]
    exact bisect h hi lo tries l r u (fun x => go x tries)
  rw [ite_eq_right empty]
  refine ArithmeticPath.via (near c.i c.e c.s t hi lo tries test dest c.m) ?_
  have q := fresh c.i c.e c.s t hi lo tries test dest c.m
  by_cases edge : (flag (t = hi) ||| flag (t = lo)) = 0
  · have lhs : lo < t := by
      by_cases eq : t = lo
      · subst t
        simp [flag,show lo ≠ hi by omega] at edge
      · omega
    have rhs : t < hi := by
      by_cases eq : t = hi
      · subst t
        simp [flag,show hi ≠ lo by omega] at edge
      · omega
    rw [ite_eq_left edge] at q
    exact ArithmeticPath.via q (ArithmeticPath.via (retry c.i c.e c.s _ _ _ _ _ _ c.m) (go _ _ lhs rhs))
  · rw [ite_eq_right edge] at q
    exact ArithmeticPath.via q (skip _)

private theorem post (h : Correct c test dest root bound)
    (hi lo t tries : Nat) (l : lo < root) (r : root ≤ hi) (u : hi ≤ bound)
    (a : lo ≤ t) (b : t ≤ hi) : Continue c hi lo t tries test dest root := by
  refine resume h hi lo t tries l r u a b (fun x n left right =>
    trial h hi lo x n l r u left right ?_)
  intro hi' lo' t' tries' l' r' u' a' b' decrease
  exact post h hi' lo' t' tries' l' r' u' a' b'
termination_by hi-lo

/-- Even an arbitrary, overflowing Newton iteration only picks a trial.
    The cost and trace are for the real bytecode from PC 1318. -/
theorem solve (h : Correct c test dest root bound) (guess tries : Nat) :
    ArithmeticPath c 1318 [guess,bound,0,tries,test,dest] dest [root] := by
  obtain ⟨l,r⟩ := h.range
  have lim := h.limit
  have go : ∀ x, 0 < x → x < bound →
      ArithmeticPath c 1362 [x,bound,0,tries,test,dest] dest [root] := by
    intro x a b
    exact trial h bound 0 x tries l r (Nat.le_refl _) a b
      (fun hi lo t n l' r' u a' b' _ => post h hi lo t n l' r' u a' b')
  have skip : ∀ x, ArithmeticPath c 1342 [x,bound,0,tries,test,dest] dest [root] :=
    fun x => ArithmeticPath.via (drop c.i c.e c.s _ _ _ _ _ _ c.m)
      (bisect h _ _ _ l r (Nat.le_refl _) go)
  have p := probe c.i c.e c.s guess bound 0 tries test dest c.m
  by_cases zero : guess = 0
  · rw [ite_eq_left zero] at p
    exact ArithmeticPath.via p (skip _)
  rw [ite_eq_right zero] at p
  have q := valid c.i c.e c.s guess bound 0 tries test dest c.m
  by_cases inside : guess < bound
  · rw [ite_eq_left inside] at q
    exact ArithmeticPath.via p (ArithmeticPath.via q (go _ (by omega) inside))
  rw [ite_eq_right inside] at q
  have last := fallback c.i c.e c.s guess bound 0 tries test dest c.m
  rw [sub (by omega) (by omega)] at last
  refine ArithmeticPath.via p (ArithmeticPath.via q (ArithmeticPath.via last ?_))
  split
  · exact skip _
  · exact go _ (by omega) (by omega)

end Loop
end FormalEVM.Stable

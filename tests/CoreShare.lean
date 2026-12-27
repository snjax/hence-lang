import Hence.Theory

/-! **A share of ThreePool never loses value**, whatever anybody does in the pool and in its token. The pool asks the token for the
supply of the shares, so the theorem is about both contracts in one history. The two moments lie between calls from outside. Who looks
in the middle of a deposit sees a share that is worth less, and `diluted_inside` says that this is so in each of them. -/
open Hence.Core Hence.Core.Spec Hence.Core.Spec.Level
hence_import ThreePool as Pool from "../examples/core/ThreePool.hence"
hence_import CurveLP as LP from "../examples/core/CurveLP.hence"
hence_together Curve with pool : Pool, lp : LP

/-- What the requests of the pool do to the supply of its shares. -/
def moves (m : String) (args vs : List Nat) (n k : Nat) : Prop :=
  if m = "totalSupply" then vs = [n] ∧ k = n
  else if m = "mint" then k = n + args.getD 1 0
  else if m = "burnFrom" then args.getD 1 0 ≤ n ∧ k = n - args.getD 1 0
  else k = n
def used (q : Request) : Prop := q.method ∈ ["totalSupply","mint","burnFrom","transfer","transferFrom"]

theorem lp_moves (a : LP.State) (c q xs) (b : LP.State) (vs) (s : LP.Answers a c (Request.method q) q.args xs b vs) (u : used q) :
    b.issuer = a.issuer ∧ moves q.method q.args vs a.shares b.shares := by
  unfold used at u
  generalize q.method = m at *
  generalize q.args = args at *
  each_step s <;> simp [moves] at u ⊢ <;> first | (simp_all; done) | grind

theorem lp_free (i : Nat) (a : LP.State) (c m xs) (b : LP.State) (s : LP.Step a c m xs b) (o : c.sender ≠ i) (u : a.issuer = i) :
    b.issuer = i ∧ b.shares = a.shares := by
  each_step s <;> simp_all

theorem pool_asks (a : Pool.State) (c m xs) (b : Pool.State) (s : Pool.Step a c m xs b) : ∀ x ∈ xs, used x.request := by
  each_step s <;> simp [used,Request.method]
  all_goals native_decide

def bal (a : Pool.State) : Fin 3 → Nat := fun i => match i with | 0 => a.reserve 0 | 1 => a.reserve 1 * 1000000000000 | 2 => a.reserve 2 * 1000000000000
def ge (A : Nat) (x : Fin 3 → Nat) (D : Nat) : Prop := Pool.level.ge (x 0) (x 1) (x 2) A D
def le (A : Nat) (x : Fin 3 → Nat) (D : Nat) : Prop := Pool.level.le (x 0) (x 1) (x 2) A D
theorem in_step {A : Nat} (h : 0 < A) : InStep (le A) (ge A) := by
  have := InStep.stable (n := 3) (c := 3*A) (d := 27) (S := fun x => x 0 + x 1 + x 2) (P := fun x => x 0 * x 1 * x 2) (by omega)
    (fun h => ⟨Nat.add_le_add (Nat.add_le_add (h 0) (h 1)) (h 2),Nat.mul_le_mul (Nat.mul_le_mul (h 0) (h 1)) (h 2)⟩)
    (fun x k => by grind) (fun x k => by grind)
  exact this

theorem part_le' {x y c : Nat} (h : y ≤ c) : x*y/c ≤ x := Nat.div_le_of_le_mul (by rw [Nat.mul_comm c]; exact Nat.mul_le_mul_left _ h)

theorem amp_rests {t e A₀ s A n x y : Nat} (h : s = A₀) (g : e = A₀) (k : A = if t < n then if s < e then s + (e - s)*x/y else s - (s - e)*x/y else e) : A = A₀ := by
  subst h; subst g
  simpa using k
theorem scaled_part {x s b n' u : Nat} (le : b ≤ s) (e : n' = s - b) : n' * (x*u) ≤ s * ((x - x*b/s)*u) := by
  subst e
  rw [← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right u (part_left le)
/-- A part of a fee is no more than the fee. -/
theorem part_of {fee share : Nat} (h : share ≤ 10000000000) : fee*share/10000000000 ≤ fee := part_le' h

/-- Three balances in the unit of the curve. -/
def bal3 (x y z : Nat) : Fin 3 → Nat := fun i => match i with | 0 => x | 1 => y * 1000000000000 | 2 => z * 1000000000000
theorem bal3_le {x y z x' y' z' : Nat} (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') : ∀ i, bal3 x y z i ≤ bal3 x' y' z' i := fun i =>
  match i with | 0 => hx | 1 => Nat.mul_le_mul_right _ hy | 2 => Nat.mul_le_mul_right _ hz

theorem ge_more {x y z x' y' z' A D : Nat} (h : Pool.level.ge x y z A D) (pos : 0 < D) (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') :
    Pool.level.ge x' y' z' A D := by
  have := Above.more (m := 4) (c := 3*A) (S := x+y+z) (Q := 27*(x*y*z)) (S' := x'+y'+z') (Q' := 27*(x'*y'*z')) pos h (by omega)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hx hy) hz))
  exact this

theorem level_pos {x y z A D : Nat} (h : Pool.level.le x y z A D) (hA : 0 < A) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : 0 < D := by
  refine Nat.pos_of_ne_zero fun zero => ?_
  subst zero
  have q : 0 < x*y*z := Nat.mul_pos (Nat.mul_pos hx hy) hz
  have s : 0 < 3*A*(x+y+z) := Nat.mul_pos (Nat.mul_pos (by decide) hA) (by omega)
  have := Nat.mul_pos s (Nat.mul_pos (by decide : 0 < 27) q)
  simp only [Pool.level.le, Nat.zero_pow (by decide : 0 < 4), Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at h; omega

/-- What leaves, in whole coins, is no more than the curve allows. -/
theorem paid {gross rate share u r y : Nat} (hs : share ≤ 10^10) (gy : gross = if y < r*u then r*u - y else 0)
    (c : gross*rate/10000000000 ≤ gross) :
    y ≤ (r - ((gross - gross*rate/10000000000)/u + gross*rate/10000000000*share/10000000000/u))*u ∨ r*u ≤ y := by
  by_cases h : y < r*u
  · left
    rw [ite_eq_left h] at gy
    generalize gross*rate/10000000000 = f at *
    have k : f*share/10000000000 ≤ f := Nat.div_le_of_le_mul (by rw [Nat.mul_comm 10000000000]; exact Nat.mul_le_mul_left _ hs)
    have k' := Nat.le_trans (Nat.div_mul_le_self (f*share/10000000000) u) k
    have o := Nat.div_mul_le_self (gross-f) u
    rw [Nat.sub_mul, Nat.add_mul]; omega
  · right; omega

abbrev x0 (a : Pool.State) := a.reserve 0
abbrev x1 (a : Pool.State) := a.reserve 1 * 1000000000000
abbrev x2 (a : Pool.State) := a.reserve 2 * 1000000000000

local macro "unit " k:term:max : term => `(if $k = 0 then 1 else 1000000000000)
/-- The numbers of a swap, without the contract. -/
theorem numbers {r r' : Nat → Nat} {i j dx D A y gross rate share : Nat} (pos : 0 < D) (hs : share ≤ 10^10) (hi : i < 3) (hj : j < 3) (ne : ¬ i = j)
    (high : Pool.level.ge
      (if 0 = j then y else if 0 = i then (if i = 0 then r 0 else if i = 1 then r 1 * 1000000000000 else r 2 * 1000000000000) + dx * unit i else r 0)
      (if 1 = j then y else if 1 = i then (if i = 0 then r 0 else if i = 1 then r 1 * 1000000000000 else r 2 * 1000000000000) + dx * unit i else r 1 * 1000000000000)
      (if 2 = j then y else if 2 = i then (if i = 0 then r 0 else if i = 1 then r 1 * 1000000000000 else r 2 * 1000000000000) + dx * unit i else r 2 * 1000000000000) A D)
    (hg : gross = if y < if j = 0 then r 0 else if j = 1 then r 1 * 1000000000000 else r 2 * 1000000000000 then
      (if j = 0 then r 0 else if j = 1 then r 1 * 1000000000000 else r 2 * 1000000000000) - y else 0)
    (hc : gross*rate/10000000000 ≤ gross)
    (new : ∀ k, r' k = (r k - if k = j then (gross - gross*rate/10000000000) / unit j + gross*rate/10000000000*share/10000000000 / unit j else 0) + if k = i then dx else 0) :
    (∀ k, r k ≤ r' k) ∨ Pool.level.ge (r' 0) (r' 1 * 1000000000000) (r' 2 * 1000000000000) A D := by
  by_cases zero : gross = 0
  · exact .inl fun k => by rw [new k]; simp [zero]
  right
  have p (u z : Nat) (e : gross = if y < z*u then z*u - y else 0) :
      y ≤ (z - ((gross - gross*rate/10000000000)/u + gross*rate/10000000000*share/10000000000/u))*u := by
    refine (paid (u := u) (r := z) hs e hc).resolve_right fun no => zero ?_
    rw [e, ite_eq_right (by omega)]
  have i3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have j3 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rw [new 0, new 1, new 2]
  clear new
  rcases i3 with rfl | rfl | rfl <;> rcases j3 with rfl | rfl | rfl <;> first
    | (exfalso; omega)
    | (simp only [reduceIte, Nat.reduceEqDiff, Nat.sub_zero, Nat.add_zero, Nat.one_ne_zero, Nat.zero_ne_one, Nat.mul_one, Nat.add_mul] at high hg ⊢
       first
       | exact ge_more high pos (by omega) (by omega) (p _ _ hg)
       | exact ge_more high pos (by omega) (p _ _ hg) (by omega)
       | exact ge_more high pos (by simpa using p 1 _ (by simpa using hg)) (by omega) (by omega))

/-- A swap never lowers the level of the curve. -/
theorem swap_keeps {a b : Pool.State} {c xs} (steady : a.startA = a.endA) (hA : 0 < a.endA) (share : a.adminShare ≤ 10^10)
    (s : Pool.Step a c "exchange" xs b) :
    (∀ k, a.reserve k ≤ b.reserve k) ∨
    ∃ D, 0 < D ∧ Pool.level.le (x0 a) (x1 a) (x2 a) a.endA D ∧ Pool.level.ge (x0 b) (x1 b) (x2 b) a.endA D := by
  each_step s
  have eA : A = a.endA := by simp_all only [Nat.lt_irrefl, ite_false, Nat.sub_self, Nat.zero_mul, Nat.zero_div, Nat.sub_zero, ite_self]
  have low := ‹Pool.level.le _ _ _ _ D›
  have high := ‹Pool.level.ge _ _ _ _ D›
  have new := ‹∀ k, b.reserve k = _›
  have hc := ‹charge ≤ _›
  have pos := level_pos low (eA ▸ hA) ‹0 < «x[0]»› ‹0 < «x[1]»› ‹0 < «x[2]»›
  have e0 := ‹«x[0]» = _›; have e1 := ‹«x[1]» = _›; have e2 := ‹«x[2]» = _›; have ec := ‹charge = _›
  have hi := ‹i < 3›; have hj := ‹j < 3›; have ne := ‹¬ i = j›
  subst eA; subst e0; subst e1; subst e2; subst ec
  -- `released` computes what leaves from the balances after `dx` has come in. For the other coin they are those before.
  refine (numbers pos share hi hj ne high ?_ hc new).imp id fun h => ⟨D,pos,low,h⟩
  clear high new hc low
  have i3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have j3 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases i3 with rfl | rfl | rfl <;> rcases j3 with rfl | rfl | rfl <;> first
    | exact absurd rfl ne
    | simp only [reduceIte, Nat.reduceEqDiff, Nat.zero_ne_one, Nat.one_ne_zero]
/-- Balances with a level above zero reach the level 1. -/
theorem level_one {A : Nat} {x : Fin 3 → Nat} (_ : 0 < A) (some : ¬ le A x 0) : ge A x 1 := by
  simp only [le,ge,Pool.level.le,Pool.level.ge] at *
  have q : 0 < x 0 * x 1 * x 2 := Nat.pos_of_ne_zero fun z => some (by simp [z])
  have p0 : 0 < x 0 := Nat.pos_of_ne_zero fun z => by simp [z] at q
  generalize x 0 * x 1 * x 2 = Q at *
  have : 3*A*1*(27*Q) ≤ 3*A*(x 0 + x 1 + x 2)*(27*Q) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  rw [Nat.add_mul]
  omega

/-- What leaves in one coin is nothing, or no more than the curve allows. -/
theorem one_left {r U X y paid kept share : Nat} (e : X = r*U) (hs : share ≤ 10000000000) (p : paid ≤ (if y < X then X - y else 0)/U)
    (k : kept = ((if y < X then X - y else 0)/U - paid)*share/10000000000) : paid + kept = 0 ∨ y ≤ (r - (paid+kept))*U := by
  subst e
  by_cases l : y < r*U
  · right
    rw [ite_eq_left l] at p k
    have a := part_of (fee := (r*U-y)/U - paid) hs
    have b := Nat.div_mul_le_self (r*U-y) U
    have c := Nat.mul_le_mul_right U (show paid + kept ≤ (r*U-y)/U by omega)
    rw [Nat.sub_mul]; omega
  · left
    rw [ite_eq_right l] at p k
    simp at p k; omega

theorem other_keeps {lp A₀ : Nat} (a : Pool.State) (c m xs) (b : Pool.State) (n n' : Nat) (_ : Pool.Valid a) (s : Pool.Step a c m xs b)
    (w : m ∉ ["ramp_A","add_liquidity","remove_liquidity","remove_liquidity_imbalance","remove_liquidity_one_coin","exchange","stop_ramp_A","donate_admin_fees"])
    (j : a.shares = lp ∧ a.startA = A₀ ∧ a.endA = A₀) (_ : 0 < n) (_ : 0 < n') (h : Moved lp moves (0 < ·) xs n n') :
    (b.shares = lp ∧ b.startA = A₀ ∧ b.endA = A₀) ∧ Worth (ge A₀) (bal a) n (bal b) n' := by
  obtain ⟨rfl,j1,j2⟩ := j
  each_step s
  all_goals first | (refine absurd ?_ w; simp; done) | skip
  all_goals follow_requests h [moves]
  all_goals
    have r := ‹∀ k, b.reserve k = a.reserve k›
    have e : bal b = bal a := by funext i; simp only [bal,r]
    rw [e,show n' = n by omega]
    exact ⟨⟨‹b.shares = _›,‹b.startA = a.startA›.trans j1,‹b.endA = a.endA›.trans j2⟩,Worth.refl⟩

theorem swap_worth {lp A₀ : Nat} (a : Pool.State) (c xs) (b : Pool.State) (n n' : Nat) (va : Pool.Valid a) (s : Pool.Step a c "exchange" xs b)
    
    (j : a.shares = lp ∧ a.startA = A₀ ∧ a.endA = A₀) (g : 0 < n) (_ : 0 < n') (h : Moved lp moves (0 < ·) xs n n') :
    (b.shares = lp ∧ b.startA = A₀ ∧ b.endA = A₀) ∧ Worth (ge A₀) (bal a) n (bal b) n' := by
  obtain ⟨rfl,j1,j2⟩ := j
  have pA : 0 < A₀ := by simp only [Pool.Valid] at va; omega
  have fee : a.adminShare ≤ 10^10 := by simp only [Pool.Valid] at va; omega
  have kept := swap_keeps (by omega) (by omega) fee s
  each_step s
  follow_requests h [moves]
  refine ⟨⟨‹b.shares = _›,‹b.startA = _›.trans j1,‹b.endA = _›.trans j2⟩,?_⟩
  rw [h]
  rcases kept with more | ⟨D,_,low,high⟩
  · exact Worth.of_parts (in_step pA) fun i => Nat.mul_le_mul_left n (bal3_le (more 0) (more 1) (more 2) i)
  · rw [j2] at low high
    exact Worth.of_level (in_step pA) g g (le := le A₀) low high (Nat.le_refl _)

theorem add_worth {lp A₀ : Nat} (a : Pool.State) (c xs) (b : Pool.State) (n n' : Nat) (va : Pool.Valid a) (s : Pool.Step a c "add_liquidity" xs b)
    
    (j : a.shares = lp ∧ a.startA = A₀ ∧ a.endA = A₀) (g : 0 < n) (g' : 0 < n') (h : Moved lp moves (0 < ·) xs n n') :
    (b.shares = lp ∧ b.startA = A₀ ∧ b.endA = A₀) ∧ Worth (ge A₀) (bal a) n (bal b) n' := by
  obtain ⟨rfl,j1,j2⟩ := j
  each_step s
  all_goals follow_requests h [moves]
  all_goals
    have pA : 0 < A₀ := by simp only [Pool.Valid] at va; omega
    have fee : a.adminShare ≤ 10000000000 := by simp only [Pool.Valid] at va; omega
    have new := ‹∀ k, b.reserve k = _›
    refine ⟨⟨‹_›,‹b.startA = _›.trans (by assumption),‹b.endA = _›.trans (by assumption)⟩,?_⟩
    have eA := amp_rests j1 j2 ‹_ = if c.time < a.endTime then _ else _›
    subst eA
    have low := ‹Pool.level.le _ _ _ _ before›
    have high := ‹Pool.level.ge _ _ _ _ after›
    have k0 := part_of (fee := «fees[0]») fee
    have k1 := part_of (fee := «fees[1]») fee
    have k2 := part_of (fee := «fees[2]») fee
    have grew := ‹before < after›
    have pB : 0 < before := by have := ‹¬ _ = 0 → before ≤ after ∧ ¬ before = 0›; omega
    have n0 := new 0; have n1 := new 1; have n2 := new 2
    simp at n0 n1 n2
    have up : ge A (bal b) after := by
      refine (in_step pA).more (x := bal3 («x[0]» - «fees[0]») («x[1]» - «fees[1]») («x[2]» - «fees[2]»)) ?_ (by omega) high
      exact bal3_le (by omega) (by omega) (by omega)
    refine Worth.of_level (in_step pA) g (by omega) (le := le A) low up ?_
    have share := ‹minted = _›
    rw [ite_eq_right (by omega)] at share
    have fair := minted_fair (s := n) pB (Nat.le_of_lt grew)
    have q := ‹_ = n ∧ _›
    have sup := q.1
    rw [sup] at share
    rw [show n' = n + n*(after-before)/before by omega]; exact fair

theorem remove_worth {lp A₀ : Nat} (a : Pool.State) (c xs) (b : Pool.State) (n n' : Nat) (va : Pool.Valid a) (s : Pool.Step a c "remove_liquidity" xs b)
    
    (j : a.shares = lp ∧ a.startA = A₀ ∧ a.endA = A₀) (_ : 0 < n) (g' : 0 < n') (h : Moved lp moves (0 < ·) xs n n') :
    (b.shares = lp ∧ b.startA = A₀ ∧ b.endA = A₀) ∧ Worth (ge A₀) (bal a) n (bal b) n' := by
  obtain ⟨rfl,j1,j2⟩ := j
  each_step s
  all_goals follow_requests h [moves]
  all_goals
    have pA : 0 < A₀ := by simp only [Pool.Valid] at va; omega
    have fee : a.adminShare ≤ 10000000000 := by simp only [Pool.Valid] at va; omega
    have new := ‹∀ k, b.reserve k = _›
    refine ⟨⟨‹_›,‹b.startA = _›.trans (by assumption),‹b.endA = _›.trans (by assumption)⟩,?_⟩
    refine Worth.of_parts (in_step pA) fun i => ?_
    have le := ‹burned ≤ _›
    match i with
    | 0 => simp [bal,new]; have := scaled_part (u := 1) (x := a.reserve 0) le (by omega : n' = _); simp_all
    | 1 => simp [bal,new]; have := scaled_part (u := 1000000000000) (x := a.reserve 1) le (by omega : n' = _); simp_all
    | 2 => simp [bal,new]; have := scaled_part (u := 1000000000000) (x := a.reserve 2) le (by omega : n' = _); simp_all

theorem imbalance_worth {lp A₀ : Nat} (a : Pool.State) (c xs) (b : Pool.State) (n n' : Nat) (va : Pool.Valid a) (s : Pool.Step a c "remove_liquidity_imbalance" xs b)
    
    (j : a.shares = lp ∧ a.startA = A₀ ∧ a.endA = A₀) (g : 0 < n) (g' : 0 < n') (h : Moved lp moves (0 < ·) xs n n') :
    (b.shares = lp ∧ b.startA = A₀ ∧ b.endA = A₀) ∧ Worth (ge A₀) (bal a) n (bal b) n' := by
  obtain ⟨rfl,j1,j2⟩ := j
  each_step s
  all_goals follow_requests h [moves]
  all_goals
    have pA : 0 < A₀ := by simp only [Pool.Valid] at va; omega
    have fee : a.adminShare ≤ 10000000000 := by simp only [Pool.Valid] at va; omega
    have new := ‹∀ k, b.reserve k = _›
    refine ⟨⟨‹_›,‹b.startA = _›.trans (by assumption),‹b.endA = _›.trans (by assumption)⟩,?_⟩
    have eA := amp_rests j1 j2 ‹_ = if c.time < a.endTime then _ else _›
    subst eA
    have low := ‹Pool.level.le _ _ _ _ before›
    have high := ‹Pool.level.ge _ _ _ _ after›
    have k0 := part_of (fee := «fees[0]») fee
    have k1 := part_of (fee := «fees[1]») fee
    have k2 := part_of (fee := «fees[2]») fee
    have n0 := new 0; have n1 := new 1; have n2 := new 2
    simp at n0 n1 n2
    have up : ge A (bal b) after := by
      rcases Nat.eq_zero_or_pos after with e | pos
      · rw [e]; exact (in_step pA).zero _
      refine (in_step pA).more (x := bal3 («x[0]» - «fees[0]») («x[1]» - «fees[1]») («x[2]» - «fees[2]»)) ?_ pos high
      exact bal3_le (by omega) (by omega) (by omega)
    refine Worth.of_level (in_step pA) g g' (le := le A) low up ?_
    have q := ‹_ = n ∧ _›
    have sup := q.1
    have enough := ‹_ * (before - after) ≤ burned * before›
    rw [sup] at enough
    rw [show n' = n - burned by omega]
    exact burned_fair ‹after ≤ before› enough

theorem one_coin_worth {lp A₀ : Nat} (a : Pool.State) (c xs) (b : Pool.State) (n n' : Nat) (va : Pool.Valid a) (s : Pool.Step a c "remove_liquidity_one_coin" xs b)
    
    (j : a.shares = lp ∧ a.startA = A₀ ∧ a.endA = A₀) (g : 0 < n) (g' : 0 < n') (h : Moved lp moves (0 < ·) xs n n') :
    (b.shares = lp ∧ b.startA = A₀ ∧ b.endA = A₀) ∧ Worth (ge A₀) (bal a) n (bal b) n' := by
  obtain ⟨rfl,j1,j2⟩ := j
  each_step s
  follow_requests h [moves]
  have pA : 0 < A₀ := by simp only [Pool.Valid] at va; omega
  have fee : a.adminShare ≤ 10000000000 := by simp only [Pool.Valid] at va; omega
  have new := ‹∀ k, b.reserve k = _›
  refine ⟨⟨‹b.shares = _›,‹b.startA = _›.trans j1,‹b.endA = _›.trans j2⟩,?_⟩
  have eA := amp_rests j1 j2 ‹_ = if c.time < a.endTime then _ else _›
  subst eA
  have low := ‹Pool.level.le _ _ _ _ before›
  -- The source computes two balances with the name `y`. This is the first one, without the fees.
  obtain ⟨y,high,p,k⟩ : ∃ y, Pool.level.ge (if 0 = i then y else «x[0]») (if 1 = i then y else «x[1]») (if 2 = i then y else «x[2]») _ after ∧
      paidOut ≤ ((if y < if i = 0 then «x[0]» else if i = 1 then «x[1]» else «x[2]» then (if i = 0 then «x[0]» else if i = 1 then «x[1]» else «x[2]») - y else 0) / if i = 0 then 1 else 1000000000000) ∧
      kept = (((if y < if i = 0 then «x[0]» else if i = 1 then «x[1]» else «x[2]» then (if i = 0 then «x[0]» else if i = 1 then «x[1]» else «x[2]») - y else 0) / if i = 0 then 1 else 1000000000000) - paidOut) * a.adminShare / 10000000000 :=
    ⟨_,‹Pool.level.ge (if 0 = i then _ else «x[0]») _ _ _ after›,‹paidOut ≤ _ / _›,‹kept = _›⟩
  have q := ‹_ = n ∧ _›
  have sup := q.1
  have enough := ‹before * _ ≤ after * _›
  rw [sup] at enough
  have x0 := ‹«x[0]» = _›; have x1 := ‹«x[1]» = _›; have x2 := ‹«x[2]» = _›
  have less : n' = n - burned := by omega
  have key : paidOut + kept = 0 ∨ ge A (bal b) after := by
    have i3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have n0 := new 0; have n1 := new 1; have n2 := new 2
    clear new
    rcases i3 with rfl | rfl | rfl <;> simp only [reduceIte,Nat.reduceEqDiff,Nat.one_ne_zero,Nat.zero_ne_one,Nat.sub_zero] at p k high n0 n1 n2
    · refine (one_left (r := a.reserve 0) (U := 1) (by omega) fee p k).imp id fun o => ?_
      rcases Nat.eq_zero_or_pos after with e | pos
      · rw [e]; exact (in_step pA).zero _
      exact (in_step pA).more (x := fun i => match i with | 0 => y | 1 => «x[1]» | 2 => «x[2]») (fun i => match i with
        | 0 => (by show y ≤ b.reserve 0; omega) | 1 => (by show «x[1]» ≤ b.reserve 1 * 1000000000000; omega) | 2 => (by show «x[2]» ≤ b.reserve 2 * 1000000000000; omega)) pos high
    · refine (one_left (r := a.reserve 1) (U := 1000000000000) (by omega) fee p k).imp id fun o => ?_
      rcases Nat.eq_zero_or_pos after with e | pos
      · rw [e]; exact (in_step pA).zero _
      exact (in_step pA).more (x := fun i => match i with | 0 => «x[0]» | 1 => y | 2 => «x[2]») (fun i => match i with
        | 0 => (by show «x[0]» ≤ b.reserve 0; omega) | 1 => (by show y ≤ b.reserve 1 * 1000000000000; rw [n1]; exact o) | 2 => (by show «x[2]» ≤ b.reserve 2 * 1000000000000; omega)) pos high
    · refine (one_left (r := a.reserve 2) (U := 1000000000000) (by omega) fee p k).imp id fun o => ?_
      rcases Nat.eq_zero_or_pos after with e | pos
      · rw [e]; exact (in_step pA).zero _
      exact (in_step pA).more (x := fun i => match i with | 0 => «x[0]» | 1 => «x[1]» | 2 => y) (fun i => match i with
        | 0 => (by show «x[0]» ≤ b.reserve 0; omega) | 1 => (by show «x[1]» ≤ b.reserve 1 * 1000000000000; omega) | 2 => (by show y ≤ b.reserve 2 * 1000000000000; rw [n2]; exact o)) pos high
  rcases key with nothing | up
  · have e : bal b = bal a := by funext i; simp [bal,new,nothing]
    rw [e]
    exact Worth.of_parts (in_step pA) fun i => Nat.mul_le_mul_right _ (by omega)
  · refine Worth.of_level (in_step pA) g g' (le := le A) (x0 ▸ x1 ▸ x2 ▸ low) up ?_
    rw [less,Nat.mul_comm n after,Nat.mul_comm (n - burned) before]
    exact enough

theorem stop_worth {lp A₀ : Nat} (a : Pool.State) (c xs) (b : Pool.State) (n n' : Nat) (_ : Pool.Valid a) (s : Pool.Step a c "stop_ramp_A" xs b)
    
    (j : a.shares = lp ∧ a.startA = A₀ ∧ a.endA = A₀) (_ : 0 < n) (_ : 0 < n') (h : Moved lp moves (0 < ·) xs n n') :
    (b.shares = lp ∧ b.startA = A₀ ∧ b.endA = A₀) ∧ Worth (ge A₀) (bal a) n (bal b) n' := by
  obtain ⟨rfl,j1,j2⟩ := j
  each_step s
  follow_requests h [moves]
  have r := ‹∀ k, b.reserve k = a.reserve k›
  have e : bal b = bal a := by funext i; simp only [bal,r]
  have eA := amp_rests j1 j2 ‹_ = if c.time < a.endTime then _ else _›
  rw [e,h]
  exact ⟨⟨‹b.shares = _›,‹b.startA = _›.trans eA,‹b.endA = _›.trans eA⟩,Worth.refl⟩

theorem donate_worth {lp A₀ : Nat} (a : Pool.State) (c xs) (b : Pool.State) (n n' : Nat) (va : Pool.Valid a) (s : Pool.Step a c "donate_admin_fees" xs b)
    
    (j : a.shares = lp ∧ a.startA = A₀ ∧ a.endA = A₀) (_ : 0 < n) (_ : 0 < n') (h : Moved lp moves (0 < ·) xs n n') :
    (b.shares = lp ∧ b.startA = A₀ ∧ b.endA = A₀) ∧ Worth (ge A₀) (bal a) n (bal b) n' := by
  obtain ⟨rfl,j1,j2⟩ := j
  each_step s
  follow_requests h [moves]
  have pA : 0 < A₀ := by simp only [Pool.Valid] at va; omega
  have new := ‹∀ k, b.reserve k = _›
  refine ⟨⟨‹b.shares = _›,‹b.startA = _›.trans j1,‹b.endA = _›.trans j2⟩,Worth.of_parts (in_step pA) fun i => ?_⟩
  have n0 := new 0; have n1 := new 1; have n2 := new 2
  simp at n0 n1 n2
  rw [h]
  exact Nat.mul_le_mul_left n (bal3_le (x := a.reserve 0) (y := a.reserve 1) (z := a.reserve 2) (by omega) (by omega) (by omega) i)

/-- One call of the pool, by anybody. -/
theorem call_keeps {lp A₀ : Nat} (a : Pool.State) (c m xs) (b : Pool.State) (n n' : Nat) (va : Pool.Valid a) (s : Pool.Step a c m xs b) (w : m ≠ "ramp_A")
    (j : a.shares = lp ∧ a.startA = A₀ ∧ a.endA = A₀) (g : 0 < n) (g' : 0 < n') (h : Moved lp moves (0 < ·) xs n n') :
    (b.shares = lp ∧ b.startA = A₀ ∧ b.endA = A₀) ∧ Worth (ge A₀) (bal a) n (bal b) n' := by
  by_cases e : m = "exchange"; · subst e; exact swap_worth a c xs b n n' va s j g g' h
  by_cases e : m = "add_liquidity"; · subst e; exact add_worth a c xs b n n' va s j g g' h
  by_cases e : m = "remove_liquidity"; · subst e; exact remove_worth a c xs b n n' va s j g g' h
  by_cases e : m = "remove_liquidity_imbalance"; · subst e; exact imbalance_worth a c xs b n n' va s j g g' h
  by_cases e : m = "remove_liquidity_one_coin"; · subst e; exact one_coin_worth a c xs b n n' va s j g g' h
  by_cases e : m = "stop_ramp_A"; · subst e; exact stop_worth a c xs b n n' va s j g g' h
  by_cases e : m = "donate_admin_fees"; · subst e; exact donate_worth a c xs b n n' va s j g g' h
  exact other_keeps a c m xs b n n' va s (by simp [*]) j g g' h

/-- `level / supply` does not fall, without division: every whole number that the level of the old balances times the new supply
reaches, that of the new balances times the old supply reaches too. The premises:
* the pool uses this token, and only the pool mints and burns,
* the amplification rests: no ramp runs, and none is started,
* somebody always holds shares. After all have left, a new share starts at another price. -/
theorem share_keeps_value {h g : Curve} (later : h ≤ g) (its : h.pool.now.shares = h.lp.me) (only : h.lp.now.issuer = h.pool.me)
    (rests : h.pool.now.startA = h.pool.now.endA) (quiet : ∀ c ∈ Spec.only .pool (g.since h), c.method ≠ "ramp_A")
    (begins : 0 < h.lp.now.shares) (held : ∀ c ∈ Spec.only .lp (g.since h), 0 < (LP.view c.result.state).shares) :
    let x := h.pool.now.reserve; let s := h.lp.now.shares; let y := g.pool.now.reserve; let t := g.lp.now.shares
    ∀ D, Pool.level.ge (t * x 0) (t * (x 1 * 10^12)) (t * (x 2 * 10^12)) h.pool.now.endA D →
      Pool.level.ge (s * y 0) (s * (y 1 * 10^12)) (s * (y 2 * 10^12)) h.pool.now.endA D := by
  have valid : Pool.Valid h.pool.now := h.pool.valid
  have pA : 0 < h.pool.now.endA := by simp only [Pool.Valid] at valid; omega
  have all := Spec.Together.coupled later (i := .pool) (j := .lp) (by decide) (I := fun a : LP.State => a.issuer = h.pool.me) (N := fun a : LP.State => a.shares)
    (Moves := moves) (G := (0 < ·)) (Q := used) (W := fun _ m => m ≠ "ramp_A")
    (J := fun a : Pool.State => a.shares = h.lp.me ∧ a.startA = h.pool.now.endA ∧ a.endA = h.pool.now.endA)
    (R := fun (a : Pool.State) n (b : Pool.State) m => 0 < n → 0 < m → Worth (ge h.pool.now.endA) (bal a) n (bal b) m) quiet held
    (fun a c m xs b _ _ s o i => lp_free _ a c m xs b s o i)
    (fun a c q xs b vs _ _ s _ u i => (lp_moves a c q xs b vs s u).imp (·.trans i) id)
    (fun a c m xs b _ _ s _ _ => pool_asks a c m xs b s)
    (fun a c m xs b n n' va _ _ s w j g g' k => (call_keeps a c m xs b n n' va s w j g g' k).imp id fun r _ _ => r)
    (fun _ _ _ _ => Worth.refl) (fun _ _ _ _ _ _ gn gm gk r q _ _ => (r gn gm).trans (in_step pA) gm (q gm gk) gn gk)
    only ⟨its,rests,rfl⟩ begins
  intro x s y t D a
  by_cases pt : 0 < t
  · exact (all begins pt).read a
  · have zero : t = 0 := by omega
    rw [zero] at a
    simp only [Nat.zero_mul] at a
    rcases Nat.eq_zero_or_pos D with rfl | pos
    · exact (in_step pA).zero (fun i => s * bal g.pool.now i)
    · exact (in_step pA).more (x := fun _ => 0) (y := fun i => s * bal g.pool.now i) (fun _ => Nat.zero_le _) pos a

/-- **In the middle of a deposit the claim is false**, in every deposit that makes new shares: the token has them already, and the pool
still has its old reserves. Another contract that reads the price of a share at this point gets a wrong one (read-only reentrancy). -/
theorem diluted_inside {a : Pool.State} {c xs} {b : Pool.State} {n n' : Nat} (va : Pool.Valid a) (s : Pool.Step a c "add_liquidity" xs b)
    (rests : a.startA = a.endA) (holders : 0 < n) (supply : Moved a.shares moves (0 < ·) xs n n') (new : n < n') :
    ¬ Worth (ge a.endA) (bal a) n (bal a) n' := by
  have pA : 0 < a.endA := by simp only [Pool.Valid] at va; omega
  each_step s
  all_goals follow_requests supply [moves]
  all_goals
    have q := ‹_ = n ∧ _›
    have eA := amp_rests rests rfl ‹_ = if c.time < a.endTime then _ else _›
    subst eA
    have low := ‹Pool.level.le _ _ _ _ before›
    have least := ‹∀ m, Pool.level.le _ _ _ _ m → before ≤ m›
    have pB : 0 < before := by have := ‹¬ _ = 0 → before ≤ after ∧ ¬ before = 0›; omega
    refine Worth.not_diluted (in_step pA) holders new (D := 1) (by decide) ?_ (le := le a.endA) low
    refine level_one pA fun zero => ?_
    have := least 0 zero
    omega

open Lean in
#eval show CoreM Unit from do
  for t in [``share_keeps_value,``diluted_inside] do
    for a in ← collectAxioms t do
      unless [``propext,``Classical.choice,``Quot.sound].contains a || (a.toString.splitOn "native_decide").length > 1 do
        throwError "{t} rests on {a}"

import FormalEVM.DSL.Examples.LiquidityRights

namespace FormalEVM.DSL.Examples.Liquidity
open scoped FormalEVM.DSL.Examples.V1

/-- Observable LP pricing state. The exact squared geometric mean per LP
    unit is `product / weight`, defined only for a positive supply. -/
structure Mark where
  x : Nat
  y : Nat
  supply : Nat
  deriving DecidableEq, Repr

def mark (s : State) : Mark := ⟨X s,Y s,S s⟩

namespace Mark

def product (a : Mark) := a.x * a.y
def weight (a : Mark) := a.supply^2
def Active (a : Mark) := 0 < a.supply
def Vacant (a : Mark) := a.supply = 0 ∧ a.x = 0 ∧ a.y = 0
def Preserved (a b : Mark) := a.product * b.weight ≤ b.product * a.weight
def Higher (a b : Mark) := a.product * b.weight < b.product * a.weight
def Flat (a b : Mark) :=
  a.x * b.supply = b.x * a.supply ∧ a.y * b.supply = b.y * a.supply

/-- Both legs clear in whole units at the indicated rates. -/
def Integral (a : Mark) (m : Nat) := a.supply ∣ a.x * m ∧ a.supply ∣ a.y * m

/-- Views and transfers have no effect. A proportional join or exit is
    neutral exactly when the indicated lot needs no rounding. -/
def Neutral (a : Mark) (q : LPCall) :=
  q.noTrade ∧ (q.name = "provide" ∨ q.name = "remove" → a.Integral (q.args.head?.getD 0))

def Exact (a : Mark) (qs : List LPCall) := ∀ q ∈ qs, a.Neutral q

/-- The labels contain successful pool requests only. A new seed is the
    publicly visible boundary of a new epoch. -/
def Unbroken (qs : List LPCall) := ∀ q ∈ qs, q.name ≠ "seed"

variable {a b c : Mark} {q : LPCall} {qs : List LPCall}

theorem Flat.refl (a : Mark) : a.Flat a := ⟨rfl,rfl⟩

theorem Flat.trans (h : a.Flat b) (k : b.Flat c) (mid : b.Active) : a.Flat c := by
  obtain ⟨hx,hy⟩ := h
  obtain ⟨kx,ky⟩ := k
  constructor
  · apply Nat.mul_right_cancel mid
    rw [Nat.mul_right_comm,hx,Nat.mul_right_comm,kx]
    ac_rfl
  · apply Nat.mul_right_cancel mid
    rw [Nat.mul_right_comm,hy,Nat.mul_right_comm,ky]
    ac_rfl

theorem Flat.value (h : a.Flat b) : a.product * b.weight = b.product * a.weight := by
  unfold product weight
  simp only [Nat.pow_two]
  calc
    _ = (a.x * b.supply) * (a.y * b.supply) := by ac_rfl
    _ = _ := by rw [h.1,h.2]; ac_rfl

private theorem same_denom {x y s t : Nat} (left : 0 < s) (right : 0 < t)
    (rate : x * t = y * s) (m : Nat) : s ∣ x * m ↔ t ∣ y * m := by
  rw [← Nat.mul_dvd_mul_iff_right right,← Nat.mul_dvd_mul_iff_right (a := t) left,
    Nat.mul_comm t s,Nat.mul_right_comm x,Nat.mul_right_comm y,rate]

theorem Flat.exact (h : a.Flat b) (pre : a.Active) (post : b.Active) :
    a.Exact qs ↔ b.Exact qs := by
  simp only [Exact,Neutral,Integral,same_denom pre post h.1,same_denom pre post h.2]

theorem product_strict {x y u v : Nat}
    (hx : 0 < x) (hy : 0 < y) (a : x ≤ u) (b : y ≤ v) (diff : ¬ (x = u ∧ y = v)) :
    x * y < u * v := by
  rcases Nat.eq_or_lt_of_le a with rfl|lt
  · exact Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_ne b (fun e => diff ⟨rfl,e⟩)) hx
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right lt hy) (Nat.mul_le_mul_left _ b)

theorem Higher.thenPreserved (h : a.Higher b) (k : b.Preserved c)
    (post : c.Active) : a.Higher c := by
  unfold Higher Preserved at *
  apply Nat.lt_of_mul_lt_mul_right (a := b.weight)
  calc
    _ = a.product * b.weight * c.weight := by ac_rfl
    _ < b.product * a.weight * c.weight := Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos post)
    _ = b.product * c.weight * a.weight := by ac_rfl
    _ ≤ c.product * b.weight * a.weight := Nat.mul_le_mul_right _ k
    _ = _ := by ac_rfl

theorem Higher.afterPreserved (h : b.Higher c) (k : a.Preserved b)
    (pre : a.Active) : a.Higher c := by
  unfold Higher Preserved at *
  apply Nat.lt_of_mul_lt_mul_right (a := b.weight)
  calc
    _ = a.product * b.weight * c.weight := by ac_rfl
    _ ≤ b.product * a.weight * c.weight := Nat.mul_le_mul_right _ k
    _ = b.product * c.weight * a.weight := by ac_rfl
    _ < c.product * b.weight * a.weight := Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos pre)
    _ = _ := by ac_rfl

/-- A dichotomy stronger than monotonicity, evaluated at the starting rates. -/
inductive Change (a : Mark) (qs : List LPCall) (b : Mark) : Prop
  | exact : a.Exact qs → a.Flat b → Change a qs b
  | gain : ¬a.Exact qs → a.Higher b → Change a qs b

theorem Change.preserved (h : Change a qs b) : a.Preserved b := by
  cases h with
  | exact _ flat => exact Nat.le_of_eq flat.value
  | gain _ lt => exact Nat.le_of_lt lt

theorem Change.strict (h : Change a qs b) : a.Higher b ↔ ∃ q ∈ qs, ¬ a.Neutral q := by
  have criterion : a.Higher b ↔ ¬ a.Exact qs := by
    cases h with
    | exact ok same => exact iff_of_false (Nat.not_lt_of_ge (Nat.le_of_eq same.value.symm)) (fun bad => bad ok)
    | gain bad lt => exact iff_of_true lt bad
  rw [criterion]
  constructor
  · intro bad
    exact Classical.byContradiction fun none => bad fun q mem =>
      Classical.byContradiction fun no => none ⟨q,mem,no⟩
  · rintro ⟨q,mem,no⟩ all
    exact no (all q mem)

theorem Change.cons (head : Change a [q] b) (tail : Change b qs c)
    (pre : a.Active) (mid : b.Active) (post : c.Active) : Change a (q::qs) c := by
  have test : a.Exact (q::qs) ↔ a.Exact [q] ∧ a.Exact qs := by simp [Exact]
  cases head with
  | gain bad lt =>
    exact .gain (fun hit => bad (test.mp hit).1) (lt.thenPreserved tail.preserved post)
  | exact ok same =>
    rw [same.exact (qs := qs) pre mid] at test
    cases tail with
    | exact rest flat => exact .exact (test.mpr ⟨ok,rest⟩) (same.trans flat mid)
    | gain bad lt =>
      exact .gain (fun hit => bad (test.mp hit).2)
        (lt.afterPreserved (Nat.le_of_eq same.value) pre)

/-- Exact rational growth has this numerator over `a.weight * b.weight`. -/
def increment (a b : Mark) := b.product * a.weight - a.product * b.weight

theorem Preserved.account (h : a.Preserved b) :
    a.product * b.weight + a.increment b = b.product * a.weight :=
  Nat.add_sub_of_le h

/-- Telescoping without divisions. Any history can be split at an arbitrary
    observation, so the total gain can be attributed to its individual steps. -/
theorem Preserved.split (left : a.Preserved b) (right : b.Preserved c) (both : a.Preserved c) :
    a.increment c * b.weight =
      a.increment b * c.weight + b.increment c * a.weight := by
  have h := congrArg (fun t => t * c.weight) left.account
  have k := congrArg (fun t => t * a.weight) right.account
  have m := congrArg (fun t => t * b.weight) both.account
  simp only [Nat.add_mul] at h k m
  rw [Nat.mul_right_comm b.product] at h
  rw [Nat.mul_right_comm c.product] at k
  rw [Nat.mul_right_comm a.product] at m
  omega

theorem growth : a.Higher b ↔ 0 < a.increment b :=
  ⟨Nat.sub_pos_of_lt, Nat.lt_of_sub_pos⟩

end Mark

open Mark

variable {s t : State} {x y m n dx dy : Nat}

/-- The exact numerator of the overpayment (join) or the underpayment
    (exit). In both cases it is in [0,n), encoded in units of 1/n. -/
def joinDust (x m n : Nat) := charge x m n * n - x * m
def exitDust (x m n : Nat) := x * m - payout x m n * n

theorem dust (x m : Nat) (live : 0 < n) :
    joinDust x m n < n ∧ exitDust x m n < n ∧
    (joinDust x m n = 0 ↔ n ∣ x*m) ∧ (exitDust x m n = 0 ↔ n ∣ x*m) := by
  obtain ⟨lo,hi,low,high⟩ := rounding x m live
  unfold joinDust exitDust
  refine ⟨by omega,by omega,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro h
    exact ⟨charge x m n,by rw [Nat.mul_comm n]; omega⟩
  · intro divides
    have equality : payout x m n * n = x*m := Nat.div_mul_cancel divides
    have less : charge x m n ≤ payout x m n := (charge_le live).mpr (Nat.le_of_eq equality.symm)
    have upper := Nat.mul_le_mul_right n less
    omega
  · intro h
    exact ⟨payout x m n,by rw [Nat.mul_comm n]; omega⟩
  · intro divides
    have equality : payout x m n * n = x*m := Nat.div_mul_cancel divides
    omega

private theorem join_gap (x m : Nat) (live : 0 < n) :
    (x + charge x m n)*n = x*(n+m) + joinDust x m n := by
  have lo := (rounding x m live).1
  rw [Nat.add_mul,Nat.mul_add,joinDust]
  omega

private theorem exit_gap (x : Nat) (fits : m ≤ n) :
    (x - payout x m n)*n = x*(n-m) + exitDust x m n := by
  have lo : payout x m n * n ≤ x*m := Nat.div_mul_le_self _ _
  have hi := Nat.mul_le_mul_left x fits
  rw [Nat.sub_mul,Nat.mul_sub,exitDust]
  omega

/-- The exact gain due to the two token roundings. The cross-term is
    included by weighting the second remainder at the new X reserve. -/
theorem growth_formula {a b : Mark} {rx ry : Nat}
    (left : b.x*a.supply = a.x*b.supply + rx)
    (right : b.y*a.supply = a.y*b.supply + ry) :
    a.increment b = rx*(a.y*b.supply) + ry*(b.x*a.supply) := by
  have lhs : b.product * a.weight =
      a.product * b.weight + (rx*(a.y*b.supply) + ry*(b.x*a.supply)) := by
    calc
      _ = (b.x*a.supply)*(b.y*a.supply) := by unfold product weight; rw [Nat.pow_two]; ac_rfl
      _ = (b.x*a.supply)*(a.y*b.supply) + (b.x*a.supply)*ry := by rw [right,Nat.mul_add]
      _ = ((a.x*b.supply + rx)*(a.y*b.supply)) + (b.x*a.supply)*ry := by rw [← left]
      _ = _ := by unfold product weight; rw [Nat.add_mul,Nat.pow_two]; ac_rfl
  rw [increment,lhs,Nat.add_sub_cancel_left]

theorem provide_growth (s : State) (lp m : Nat) (live : 0 < S s) :
    (mark s).increment (mark (provide s lp m)) =
      joinDust (X s) m (S s) * (Y s*(S s+m)) +
      joinDust (Y s) m (S s) * ((X s + charge (X s) m (S s))*S s) :=
  growth_formula (a := mark s) (b := mark (provide s lp m)) (join_gap _ _ live) (join_gap _ _ live)

theorem remove_growth (s : State) (lp : Nat) (fits : m ≤ S s) :
    (mark s).increment (mark (remove s lp m)) =
      exitDust (X s) m (S s) * (Y s*(S s-m)) +
      exitDust (Y s) m (S s) * ((X s - payout (X s) m (S s))*S s) :=
  growth_formula (a := mark s) (b := mark (remove s lp m)) (exit_gap _ fits) (exit_gap _ fits)

/-- Slack in the exact fee-adjusted inequality. -/
def tradeDust (x y dx dy : Nat) := v1NetPermille * (dx * (y-dy)) - 1000 * (x*dy)

theorem input_dust (x y dx : Nat) :
    tradeDust x y dx (V1.exactIn x y dx) =
      (v1NetPermille*dx*y) % (1000*x + v1NetPermille*dx) := by
  let p := v1NetPermille*dx*y
  let d := 1000*x + v1NetPermille*dx
  have expansion : d * (p / d) = 1000 * (x * (p/d)) + v1NetPermille * (dx * (p/d)) :=
    by rw [← Nat.mul_assoc,← Nat.mul_assoc v1NetPermille,← Nat.add_mul]
  have division := Nat.mod_add_div p d
  rw [expansion] at division
  change v1NetPermille * (dx * (y-p/d)) - 1000 * (x*(p/d)) = p%d
  rw [Nat.mul_sub,Nat.mul_sub,← Nat.mul_assoc v1NetPermille dx y]
  change p - v1NetPermille*(dx*(p/d)) - 1000*(x*(p/d)) = p%d
  omega

/-- Exact-output quotes add one even for an integral quotient. The
    remainder in this direction lies in (0,d], unlike exact-input. -/
theorem output_dust (x y dy : Nat) :
    tradeDust x y (V1.exactOut x y dy) dy =
      v1NetPermille*(y-dy) - (1000*x*dy) % (v1NetPermille*(y-dy)) := by
  let p := 1000*x*dy
  let d := v1NetPermille*(y-dy)
  have division := Nat.mod_add_div p d
  change v1NetPermille * ((p/d+1)*(y-dy)) - 1000*(x*dy) = d - p%d
  rw [Nat.mul_comm (p/d+1),← Nat.mul_assoc v1NetPermille,← Nat.mul_assoc 1000]
  change d * (p/d+1) - p = d - p%d
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem trade_growth (s : State) (d : V1.Direction)
    (fair : V1.Fair (s d.input) (s d.output) dx dy) (fit : dy ≤ s d.output) :
    1000 * (mark s).increment (mark (d.update s dx dy)) =
      ((1000 - v1NetPermille) * (dx * (s d.output - dy)) + tradeDust (s d.input) (s d.output) dx dy) * S s ^ 2 := by
  have products : (mark s).product = s d.input * s d.output ∧
      (mark (d.update s dx dy)).product = (s d.input + dx) * (s d.output - dy) ∧
      (mark (d.update s dx dy)).weight = S s ^ 2 := by
    cases d
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨Nat.mul_comm _ _,Nat.mul_comm _ _,rfl⟩
  rw [increment,products.1,products.2.1,products.2.2,show (mark s).weight = S s^2 from rfl,
    ← Nat.sub_mul,← Nat.mul_assoc]
  apply congrArg (· * S s ^ 2)
  have totals : s d.input * (s d.output - dy) + s d.input * dy = s d.input * s d.output := by
    rw [← Nat.mul_add,Nat.sub_add_cancel fit]
  rw [Nat.add_mul]
  unfold V1.Fair at fair
  unfold tradeDust
  omega

theorem trade_strict (s : State) (d : V1.Direction) (live : 0 < S s)
    (hx : 0 < s d.input) (paid : 0 < dy) (fit : dy < s d.output)
    (fair : V1.Fair (s d.input) (s d.output) dx dy) :
    (mark s).Higher (mark (d.update s dx dy)) := by
  have growth := trade_growth s d fair (Nat.le_of_lt fit)
  have gross : 0 < dx * (s d.output - dy) := by
    have := Nat.mul_pos hx paid
    unfold V1.Fair at fair
    omega
  have bound := Nat.mul_pos
    (Nat.add_pos_left (Nat.mul_pos (by decide : 0 < (1000 - v1NetPermille)) gross)
      (tradeDust (s d.input) (s d.output) dx dy))
    (Nat.pow_pos live (n := 2))
  rw [← growth] at bound
  rw [Mark.growth]
  omega

variable {q : LPCall} {lp : Nat} {name : String} {args : List Nat} {static : Bool}
  {rs : List Reply} {p : Plan}

private theorem resize_change (pre : Valid s) (live : 0 < S s) (after : 0 < S t)
    (rate : Rates s t) (test : (mark s).Exact [q] ↔ (mark s).Flat (mark t)) :
    (mark s).Change [q] (mark t) := by
  by_cases same : (mark s).Flat (mark t)
  · exact .exact (test.mpr same) same
  refine .gain (fun ok => same (test.mp ok)) ?_
  obtain ⟨a,b⟩ := pre.positive live
  have higher := Mark.product_strict (Nat.mul_pos a after) (Nat.mul_pos b after) rate.1 rate.2 same
  change X s * Y s * S t ^ 2 < X t * Y t * S s ^ 2
  simp only [Nat.pow_two]
  calc
    _ = (X s * S t) * (Y s * S t) := by ac_rfl
    _ < _ := higher
    _ = _ := by ac_rfl

theorem Success.change (step : Success s lp name args static rs p t) (pre : Valid s)
    (live : 0 < S s) (after : 0 < S t) :
    (mark s).Change [⟨name,args,lp⟩] (mark t) := by
  cases step with
  | seed _ _ vacant => exact False.elim (Nat.ne_of_gt live vacant)
  | @provide m a b _ _ _ active =>
    apply resize_change pre live after (rates_provide lp m active)
    simp [Mark.Exact,Neutral,LPCall.noTrade,Flat,Integral,mark]
    change (S s ∣ X s*m ∧ S s ∣ Y s*m) ↔
      X s*(S s+m) = (X s + charge (X s) m (S s))*S s ∧
      Y s*(S s+m) = (Y s + charge (Y s) m (S s))*S s
    rw [join_gap _ _ live,join_gap _ _ live,← (dust _ _ live).2.2.1,← (dust _ _ live).2.2.1]
    omega
  | @remove m a b _ _ _ _ enough =>
    have fits := Nat.le_trans enough (pre.limit lp)
    apply resize_change pre live after (rates_remove s lp m)
    simp [Mark.Exact,Neutral,LPCall.noTrade,Flat,Integral,mark]
    change (S s ∣ X s*m ∧ S s ∣ Y s*m) ↔
      X s*(S s-m) = (X s - payout (X s) m (S s))*S s ∧
      Y s*(S s-m) = (Y s - payout (Y s) m (S s))*S s
    rw [exit_gap _ fits,exit_gap _ fits,← (dust _ _ live).2.2.2,← (dust _ _ live).2.2.2]
    omega
  | transfer =>
    exact .exact (by simp [Mark.Exact,Neutral,LPCall.noTrade]) (Flat.refl _)
  | swap d _ _ hx hy pos enough =>
    exact .gain (by cases d <;> simp [Mark.Exact,Neutral,LPCall.noTrade,V1.Direction.swap])
      (trade_strict _ d live hx (Nat.lt_of_lt_of_le pos enough) (V1.input_bound hx hy _)
        (V1.input_fair hx _ _))
  | buy d _ _ hx pos hy =>
    exact .gain (by cases d <;> simp [Mark.Exact,Neutral,LPCall.noTrade,V1.Direction.buy])
      (trade_strict _ d live hx pos hy (V1.output_fair hy _))
  | read found body =>
    refine .exact ?_ (Flat.refl _)
    simp only [Mark.Exact,forall_eq,Neutral,LPCall.noTrade,
      List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro (rfl|rfl|rfl|rfl) <;> cases found <;> contradiction
    · rintro (rfl|rfl) <;> cases found <;> contradiction

end FormalEVM.DSL.Examples.Liquidity

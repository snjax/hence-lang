import FormalEVM.DSL.Examples.LiquidityMath
import FormalEVM.DSL.Examples.V1Execution

namespace FormalEVM.DSL.Examples.Liquidity

open V1 (Direction pull push settledPlan Fair)

/-- In addition to the on-chain contract specification, empty supply and
    empty reserves coincide. This is derived from execution, never assumed
    by a deployed method. -/
structure Valid (s : State) : Prop where
  issued : FieldTotal s "units" (S s)
  status : (S s = 0 ∧ X s = 0 ∧ Y s = 0) ∨ (0 < S s ∧ 0 < X s ∧ 0 < Y s)

variable {s t : State} {lp dst m a b dx dy : Nat}

theorem invariant_iff (s : State) : Liquidity.invariant s ↔ FieldTotal s "units" (S s) := by
  simp [Contract.invariant,Liquidity,Invariant.holdsAt,Expr.eval,S]

theorem Valid.initial : Valid empty := ⟨FieldTotal.zero _,.inl ⟨rfl,rfl,rfl⟩⟩

theorem Valid.invariant (h : Valid s) : Liquidity.invariant s := (invariant_iff s).mpr h.issued

theorem Valid.positive (h : Valid s) (active : 0 < S s) : 0 < X s ∧ 0 < Y s :=
  (h.status.resolve_left fun z => (Nat.ne_of_gt active) z.1).2

theorem Valid.limit (h : Valid s) (lp : Nat) : U s lp ≤ S s := h.issued.bound _

-- One definition for the four simultaneous equations. In particular a
-- redemption is not a sequence of EVM writes to balances and reserves.
def resize (s : State) (lp units total left right : Nat) : State :=
  replace (replace (replace (replace s (.field "units" lp) units)
    (.scalar "shares") total) (.scalar "reserveA") left) (.scalar "reserveB") right

def seed (s : State) (lp a b : Nat) := resize s lp a a a b

def provide (s : State) (lp m : Nat) :=
  resize s lp (U s lp + m) (S s + m)
    (X s + charge (X s) m (S s)) (Y s + charge (Y s) m (S s))

def remove (s : State) (lp m : Nat) :=
  resize s lp (U s lp - m) (S s - m)
    (X s - payout (X s) m (S s)) (Y s - payout (Y s) m (S s))

def transfer (s : State) (src dst m : Nat) := move s (.field "units" src) (.field "units" dst) m

theorem Valid.resize {units total x y : Nat} (h : Valid s)
    (delta : total + U s lp = S s + units)
    (live : (total = 0 ∧ x = 0 ∧ y = 0) ∨ (0 < total ∧ 0 < x ∧ 0 < y)) :
    Valid (resize s lp units total x y) := by
  obtain ⟨n,hn,eq⟩ := FieldTotal.update (owner := lp) (b := Liquidity.resize s lp units total x y)
    h.issued (by intro i hi; simp [Liquidity.resize,replace,hi])
  simp [Liquidity.resize,replace] at eq
  have same : n = total := Nat.add_right_cancel (eq.trans delta.symm)
  subst n
  exact ⟨hn,live⟩

theorem Valid.seed (h : Valid s) (lp : Nat) (vacant : S s = 0) (pa : 0 < a) (pb : 0 < b) :
    Valid (seed s lp a b) :=
  h.resize (by have := h.limit lp; omega) (.inr ⟨pa,pa,pb⟩)

theorem Valid.provide (h : Valid s) (lp m : Nat) (active : 0 < S s) :
    Valid (provide s lp m) := by
  obtain ⟨left,right⟩ := h.positive active
  exact h.resize (by omega) (.inr ⟨by omega,by omega,by omega⟩)

theorem Valid.remove (h : Valid s) (fits : m ≤ U s lp) (pos : 0 < m) :
    Valid (remove s lp m) := by
  have enough := Nat.le_trans fits (h.limit lp)
  have active := Nat.lt_of_lt_of_le pos enough
  obtain ⟨left,right⟩ := h.positive active
  apply h.resize (by omega)
  rcases Nat.eq_or_lt_of_le enough with rfl | partialExit
  · exact .inl (by simp [payout_all active])
  exact .inr ⟨by omega,Nat.sub_pos_of_lt (payout_lt partialExit left),
    Nat.sub_pos_of_lt (payout_lt partialExit right)⟩

theorem rates_seed (h : Valid s) (lp a b : Nat) (vacant : S s = 0) :
    Rates s (seed s lp a b) := by
  obtain ⟨_,left,right⟩ := h.status.resolve_right (by intro p; omega)
  simp [Rates,vacant,left,right]

theorem rates_provide (lp m : Nat) (active : 0 < S s) : Rates s (provide s lp m) :=
  ⟨join_rate _ _ active,join_rate _ _ active⟩

theorem rates_remove (s : State) (lp m : Nat) : Rates s (remove s lp m) :=
  ⟨exit_rate _ _ _,exit_rate _ _ _⟩

theorem rates_transfer (s : State) (src dst m : Nat) : Rates s (transfer s src dst m) :=
  ⟨Nat.le_refl _,Nat.le_refl _⟩

def seedPlan (lp a b : Nat) : Plan :=
  {result := .success 0,
   trace := [.call 30 pull [lp,256,a] (.certified "Token") .closed (.returned 1),
             .call 40 pull [lp,256,b] (.certified "Token") .closed (.returned 1),
             .log "Seed" [lp,a,b]],
   updates := [.assign (.field "units" lp) a,.assign (.scalar "shares") a,
     .assign (.scalar "reserveA") a,.assign (.scalar "reserveB") b]}

def providePlan (lp m a b : Nat) : Plan :=
  {result := .success 0,
   trace := [.call 30 pull [lp,256,a] (.certified "Token") .closed (.returned 1),
             .call 40 pull [lp,256,b] (.certified "Token") .closed (.returned 1),
             .log "Provided" [lp,m,a,b]],
   updates := [.credit (.field "units" lp) m,.credit (.scalar "shares") m,
     .credit (.scalar "reserveA") a,.credit (.scalar "reserveB") b]}

def removePlan (lp m a b : Nat) : Plan :=
  {result := .success 0,
   trace := [.call 30 push [lp,a] (.certified "Token") .closed (.returned 1),
             .call 40 push [lp,b] (.certified "Token") .closed (.returned 1),
             .log "Removed" [lp,m,a,b]],
   updates := [.debit (.field "units" lp) m,.debit (.scalar "shares") m,
     .debit (.scalar "reserveA") a,.debit (.scalar "reserveB") b]}

def transferPlan (src dst m : Nat) : Plan :=
  {result := .success 1,trace := [.log "Transfer" [src,dst,m]],
   updates := [.unknown (.field "units" src),.credit (.field "units" dst) m]}

def adding (s : State) (lp m : Nat) : Plan :=
  providePlan lp m (charge (X s) m (S s)) (charge (Y s) m (S s))

def exiting (s : State) (lp m : Nat) : Plan :=
  removePlan lp m (payout (X s) m (S s)) (payout (Y s) m (S s))

theorem seed_equations (s : State) (lp a b : Nat) :
    Equations (seedPlan lp a b).updates s (seed s lp a b) := by
  intro k
  by_cases u : Key.field "units" lp = k
  · subst k; simp [seedPlan,seed,resize,replace,equation,Update.target,Equation.holds]
  by_cases v : Key.scalar "shares" = k
  · subst k; simp [seedPlan,seed,resize,replace,equation,Update.target,Equation.holds]
  by_cases x : Key.scalar "reserveA" = k
  · subst k; simp [seedPlan,seed,resize,replace,equation,Update.target,Equation.holds]
  by_cases y : Key.scalar "reserveB" = k
  · subst k; simp [seedPlan,seed,resize,replace,equation,Update.target,Equation.holds]
  simp [seedPlan,seed,resize,replace,equation,Update.target,Equation.holds,u,v,x,y]

theorem provide_equations (s : State) (lp m : Nat) :
    Equations (adding s lp m).updates s (provide s lp m) := by
  intro k
  by_cases u : Key.field "units" lp = k
  · subst k; simp [adding,providePlan,provide,U,resize,replace,equation,Update.target,Equation.holds]
  by_cases v : Key.scalar "shares" = k
  · subst k; simp [adding,providePlan,provide,S,resize,replace,equation,Update.target,Equation.holds]
  by_cases x : Key.scalar "reserveA" = k
  · subst k; simp [adding,providePlan,provide,X,resize,replace,equation,Update.target,Equation.holds]
  by_cases y : Key.scalar "reserveB" = k
  · subst k; simp [adding,providePlan,provide,Y,resize,replace,equation,Update.target,Equation.holds]
  simp [adding,providePlan,provide,resize,replace,equation,Update.target,Equation.holds,u,v,x,y]

theorem remove_equations (h : Valid s) (fits : m ≤ U s lp) :
    Equations (exiting s lp m).updates s (remove s lp m) := by
  have total := Nat.le_trans fits (h.limit lp)
  have left := payout_le total (X s)
  have right := payout_le total (Y s)
  simp only [S,U,X,Y] at fits total left right
  intro k
  by_cases u : Key.field "units" lp = k
  · subst k; simp [exiting,removePlan,remove,U,resize,replace,equation,Update.target,Equation.holds,
      fits,Nat.sub_add_cancel]
  by_cases v : Key.scalar "shares" = k
  · subst k; simp [exiting,removePlan,remove,S,resize,replace,equation,Update.target,Equation.holds,
      total,Nat.sub_add_cancel]
  by_cases x : Key.scalar "reserveA" = k
  · subst k; simp [exiting,removePlan,remove,X,S,resize,replace,equation,Update.target,Equation.holds,
      left,Nat.sub_add_cancel]
  by_cases y : Key.scalar "reserveB" = k
  · subst k; simp [exiting,removePlan,remove,Y,S,resize,replace,equation,Update.target,Equation.holds,
      right,Nat.sub_add_cancel]
  simp [exiting,removePlan,remove,resize,replace,equation,Update.target,Equation.holds,u,v,x,y]

theorem transfer_iff (h : Valid s) :
    (transferPlan lp dst m).realizes Liquidity s t ↔
      m ≤ U s lp ∧ t = transfer s lp dst m := by
  change (Equations _ _ _ ∧ Liquidity.invariant t) ↔ _
  rw [invariant_iff]
  constructor
  · rintro ⟨eq,total⟩
    have supply : S t = S s := eq.frame (by simp [transferPlan,Update.target])
    rw [supply] at total
    exact (FieldTotal.transfer_iff h.issued).mp ⟨eq,total⟩
  · rintro ⟨fits,rfl⟩
    exact (FieldTotal.transfer_iff h.issued).mpr ⟨fits,rfl⟩

theorem Valid.transfer (h : Valid s) (dst : Nat) (fits : m ≤ U s lp) :
    Valid (transfer s lp dst m) :=
  ⟨((FieldTotal.transfer_iff (dst := dst) h.issued).mpr ⟨fits,rfl⟩).2,h.status⟩

theorem trade_valid (h : Valid s) (d : Direction)
    (pos : 0 < s d.input) (bound : dy < s d.output) (dx : Nat) :
    Valid (d.update s dx dy) := by
  have active : 0 < S s := by
    rcases h.status with ⟨_,left,right⟩ | live
    · cases d
      · exact False.elim ((Nat.ne_of_gt pos) left)
      · exact False.elim ((Nat.ne_of_gt pos) right)
    · exact live.1
  have issued := h.issued
  have left := Nat.add_pos_left pos dx
  have right := Nat.sub_pos_of_lt bound
  cases d <;> simp [Direction.input,Direction.output] at left right
  · exact ⟨by simpa [S,FieldTotal,Direction.update,credit,replace,
      Direction.input,Direction.output] using issued,.inr ⟨active,left,right⟩⟩
  · exact ⟨by simpa [S,FieldTotal,Direction.update,credit,replace,
      Direction.input,Direction.output] using issued,.inr ⟨active,right,left⟩⟩

theorem trade_value (s : State) (d : Direction)
    (fair : Fair (s d.input) (s d.output) dx dy) (fits : dy ≤ s d.output) :
    NoDilution s (d.update s dx dy) := by
  have gain := fair.product fits
  cases d
  · exact Nat.mul_le_mul_right _ gain
  · rw [Nat.mul_comm, Nat.mul_comm _ (s Direction.bToA.output - dy)] at gain
    exact Nat.mul_le_mul_right _ gain

end FormalEVM.DSL.Examples.Liquidity

import FormalEVM.DSL.Examples.LiquidityEpochs

namespace FormalEVM.DSL.Examples.Liquidity
open scoped FormalEVM.DSL.Examples.V1

namespace Mark

/-- Numerators of the changes in XY/S². Both use denominator
    1000 * scale * starting weight * ending weight. The two columns
    separate explicit fees from integer rounding, including the +1 in
    the exact-output quote. No divisions of the accumulated gain. -/
structure Book where
  result : Mark
  fees : Nat := 0
  rounding : Nat := 0
  scale : Nat := 1
  deriving DecidableEq, Repr

def fill (x y dx dy supply : Nat) (reverse : Bool) : Book where
  result := if reverse then ⟨y-dy,x+dx,supply⟩ else ⟨x+dx,y-dy,supply⟩
  fees := (1000 - v1NetPermille) * (dx * (y-dy)) * supply^2
  rounding := tradeDust x y dx dy * supply^2

def join (a : Mark) (m : Nat) : Book :=
  let t := a.supply + m
  let x := a.x + charge a.x m a.supply
  let y := a.y + charge a.y m a.supply
  { result := ⟨x,y,t⟩
    rounding := 1000 * (joinDust a.x m a.supply * (a.y*t) +
      joinDust a.y m a.supply * (x*a.supply)) }

def exit (a : Mark) (m : Nat) : Book :=
  let t := a.supply - m
  let x := a.x - payout a.x m a.supply
  let y := a.y - payout a.y m a.supply
  { result := ⟨x,y,t⟩
    rounding := 1000 * (exitDust a.x m a.supply * (a.y*t) +
      exitDust a.y m a.supply * (x*a.supply)) }

/-- Off-chain accounting from successful public requests only. This code
    consumes no after-states, EVM logs, return data or token balances. -/
def entry (a : Mark) (q : LPCall) : Book :=
  let m := q.args.head?.getD 0
  if q.name = "seed" then {result := ⟨m,q.args[1]?.getD 0,m⟩}
  else if q.name = "provide" then a.join m
  else if q.name = "remove" then a.exit m
  else if q.name = "swapA" then fill a.x a.y m (V1.exactIn a.x a.y m) a.supply false
  else if q.name = "swapB" then fill a.y a.x m (V1.exactIn a.y a.x m) a.supply true
  else if q.name = "buyB" then fill a.x a.y (V1.exactOut a.x a.y m) m a.supply false
  else if q.name = "buyA" then fill a.y a.x (V1.exactOut a.y a.x m) m a.supply true
  else {result := a}

/-- Add the first and remaining changes using the intermediate squared
    supply as a common factor. The scale can grow with the number of
    steps. This is an exact reference computation for proofs and audits. -/
def combine (a : Mark) (head rest : Book) : Book where
  result := rest.result
  fees := head.fees * (rest.result.weight * rest.scale) + rest.fees * a.weight
  rounding := head.rounding * (rest.result.weight * rest.scale) + rest.rounding * a.weight
  scale := head.result.weight * rest.scale

def account (a : Mark) : List LPCall → Book
  | [] => {result := a}
  | q :: qs =>
    let first := a.entry q
    combine a first (first.result.account qs)

structure Attributed (a b : Mark) (book : Book) : Prop where
  last : book.result = b
  positive : 0 < book.scale
  total : 1000 * a.increment b * book.scale = book.fees + book.rounding

variable {a b c : Mark} {q : LPCall} {qs : List LPCall} {head rest : Book}

theorem Attributed.balance (ok : Attributed a b head) (legal : a.Preserved b) :
    1000 * (a.product * b.weight) * head.scale + head.fees + head.rounding =
      1000 * (b.product * a.weight) * head.scale := by
  rw [← legal.account,Nat.mul_add,Nat.add_mul,ok.total,Nat.add_assoc]

theorem Attributed.extend
    (first : head.result = b)
    (amount : 1000 * a.increment b = head.fees + head.rounding)
    (tail : Attributed b c rest) (live : b.Active)
    (left : a.Preserved b) (right : b.Preserved c) (both : a.Preserved c) :
    Attributed a c (combine a head rest) := by
  refine ⟨tail.last,?_,?_⟩
  · simp only [combine,first]
    exact Nat.mul_pos (Nat.pow_pos live) tail.positive
  · simp only [combine,first,tail.last]
    calc
      _ = 1000 * (a.increment c * b.weight) * rest.scale := by ac_rfl
      _ = 1000 * (a.increment b * c.weight + b.increment c * a.weight) * rest.scale := by
        rw [left.split right both]
      _ = (1000 * a.increment b) * (c.weight * rest.scale) +
          (1000 * b.increment c * rest.scale) * a.weight := by rw [Nat.mul_add,Nat.add_mul]; ac_rfl
      _ = _ := by rw [amount,tail.total,Nat.add_mul,Nat.add_mul]; ac_rfl

end Mark

variable {s t u : State} {lp : Nat} {name : String} {args : List Nat}
  {static : Bool} {rs : List Reply} {p : Plan} {qs : List LPCall}

open Mark

private theorem same_entry (a : Mark) :
    1000 * a.increment a = 0 + 0 := by simp [increment]

theorem Success.entry (step : Success s lp name args static rs p t) (pre : Valid s) :
    let row := (mark s).entry ⟨name,args,lp⟩
    row.result = mark t ∧ 1000 * (mark s).increment (mark t) = row.fees + row.rounding := by
  cases step with
  | @seed x y _ _ vacant =>
    refine ⟨rfl,?_⟩
    change 1000 * (mark s).increment (mark (Liquidity.seed s lp x y)) = 0 + 0
    simp [increment,weight,mark,vacant]
  | @provide m a b _ _ _ active =>
    refine ⟨rfl,?_⟩
    rw [provide_growth s lp m active]
    exact (Nat.zero_add _).symm
  | @remove m a b _ _ _ _ fits =>
    refine ⟨rfl,?_⟩
    rw [remove_growth s lp (Nat.le_trans fits (pre.limit lp))]
    exact (Nat.zero_add _).symm
  | transfer => exact ⟨rfl,same_entry _⟩
  | @swap d dx _ _ _ hx hy =>
    have h := trade_growth s d (V1.input_fair hx _ dx) (Nat.le_of_lt (V1.input_bound hx hy dx))
    rw [Nat.add_mul] at h
    cases d <;> exact ⟨rfl,h⟩
  | @buy d dy _ _ _ _ _ hy =>
    have h := trade_growth s d (V1.output_fair hy (s d.input)) (Nat.le_of_lt hy)
    rw [Nat.add_mul] at h
    cases d <;> exact ⟨rfl,h⟩
  | read found body =>
    have other : name ∉ ["seed","provide","remove","swapA","swapB","buyA","buyB"] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> cases found <;> contradiction
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at other
    simp only [Mark.entry,other.1,other.2.1,other.2.2.1,other.2.2.2.1,
      other.2.2.2.2.1,other.2.2.2.2.2.1,other.2.2.2.2.2.2,↓reduceIte]
    exact ⟨trivial,same_entry _⟩

/-- Exact allocation over all successful steps of a live interval.
    This includes changing supply, multiple traders and exact-output
    swaps. No instantaneous balance or real-valued oracle is assumed. -/
theorem Activity.attribution (h : Activity s qs u) (pre : Valid s)
    (finish : 0 < S u) (continuous : Unbroken qs) :
    Attributed (mark s) (mark u) ((mark s).account qs) := by
  induction h with
  | nil => exact ⟨rfl,Nat.zero_lt_succ 0,by simp [account,increment]⟩
  | @cons s t u q rest rs out static spec ok tail ih =>
    have user : q.sender < 2^160 := by simpa [Ty.fits] using spec.2.1
    obtain ⟨_,step,_⟩ := (success_iff pre user).mp ⟨spec,ok⟩
    have suffix : Unbroken rest := fun x mem => continuous x (List.mem_cons_of_mem _ mem)
    have next := (step.solved pre).1
    obtain ⟨mid,right⟩ := tail.epoch next finish suffix
    obtain ⟨live,both⟩ := (Activity.cons spec ok tail).epoch pre finish continuous
    have left := step.change pre live mid
    have row : ((mark s).entry q).result = mark t := (step.entry pre).1
    rw [account,row]
    exact Attributed.extend row (step.entry pre).2 (ih next finish suffix) mid
      left.preserved right.preserved both.preserved

namespace Mark

/-- A zero-rounding test for one request at its actual starting mark.
    For exact output the +1 rule leaves positive slack even at an exact
    division. For an exact input the remainder may vanish. -/
def clears (a : Mark) (q : LPCall) : Bool :=
  let m := q.args.head?.getD 0
  if q.name = "swapA" then decide ((v1NetPermille*m*a.y) % (1000*a.x + v1NetPermille*m) = 0)
  else if q.name = "swapB" then decide ((v1NetPermille*m*a.x) % (1000*a.y + v1NetPermille*m) = 0)
  else !a.charges q

def integralPath (a : Mark) : List LPCall → Bool
  | [] => true
  | q :: qs => a.clears q && (a.entry q).result.integralPath qs

private theorem quiet_entry {q : LPCall} (a : Mark) (quiet : q.noTrade) :
    (a.entry q).fees = 0 ∧ (a.clears q = true ↔ ¬(a.charges q = true)) := by
  simp only [LPCall.noTrade,List.mem_cons,List.not_mem_nil,or_false,not_or] at quiet
  simp only [entry,clears,quiet.1,quiet.2.1,quiet.2.2.1,quiet.2.2.2,↓reduceIte,
    Bool.not_eq_true',Bool.not_eq_true,iff_self,and_true]
  split <;> first | rfl | (split <;> first | rfl | (split <;> rfl))

private theorem filled {x y dx dy supply : Nat} (reverse : Bool)
    (live : 0 < supply) (hx : 0 < x) (paid : 0 < dy) (fair : V1.Fair x y dx dy) :
    (fill x y dx dy supply reverse).fees ≠ 0 ∧
    ((fill x y dx dy supply reverse).rounding = 0 ↔ tradeDust x y dx dy = 0) := by
  have gross : 0 < dx * (y-dy) := by
    have := Nat.mul_pos hx paid
    unfold V1.Fair at fair
    omega
  have pos : 0 < supply ^ 2 := Nat.pow_pos live
  exact ⟨Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos (by decide : 0 < (1000 - v1NetPermille)) gross) pos),
    by simp only [fill,Nat.mul_eq_zero,Nat.ne_of_gt pos,or_false]⟩

private theorem buy_dust {x y dy : Nat} (fit : dy < y) :
    tradeDust x y (V1.exactOut x y dy) dy ≠ 0 := by
  rw [output_dust]
  exact Nat.ne_of_gt (Nat.sub_pos_of_lt (Nat.mod_lt _ (by omega)))

end Mark

theorem Success.columns (step : Success s lp name args static rs p t) (pre : Valid s)
    (live : 0 < S s) (after : 0 < S t) :
    let q := LPCall.mk name args lp
    let row := (mark s).entry q
    (row.fees = 0 ↔ q.noTrade) ∧
    (row.rounding = 0 ↔ (mark s).clears q = true) := by
  let q : LPCall := ⟨name,args,lp⟩
  change (((mark s).entry q).fees = 0 ↔ q.noTrade) ∧
    (((mark s).entry q).rounding = 0 ↔ (mark s).clears q = true)
  by_cases quiet : q.noTrade
  · obtain ⟨fee,test⟩ := quiet_entry (mark s) quiet
    have bound : 1000 * (mark s).increment (mark t) =
        ((mark s).entry q).fees + ((mark s).entry q).rounding := (step.entry pre).2
    have condition : (mark s).Higher (mark t) ↔ ∃ x ∈ [q], ¬(mark s).Neutral x :=
      (step.change pre live after).strict
    simp only [List.mem_singleton,exists_eq_left,← charges_iff,growth] at condition
    refine ⟨iff_of_true fee quiet,?_⟩
    rw [test,← condition]
    omega
  dsimp only [q] at quiet ⊢
  clear q
  cases step with
  | @swap d dx _ _ _ hx hy pos enough =>
    have h := fun r => filled r live hx (Nat.lt_of_lt_of_le pos enough) (V1.input_fair hx _ dx)
    have exactInput := fun r => (h r).2
    simp only [input_dust] at exactInput
    cases d
    · exact ⟨iff_of_false (h false).1 quiet,(exactInput false).trans decide_eq_true_iff.symm⟩
    · exact ⟨iff_of_false (h true).1 quiet,(exactInput true).trans decide_eq_true_iff.symm⟩
  | @buy d dy _ _ _ hx paid fit =>
    have h := fun r => filled r live hx paid (V1.output_fair fit _)
    have bad := buy_dust (x := s d.input) fit
    cases d
    · exact ⟨iff_of_false (h false).1 quiet,iff_of_false (fun z => bad ((h false).2.mp z))
        (by simp [clears,charges,V1.Direction.buy])⟩
    · exact ⟨iff_of_false (h true).1 quiet,iff_of_false (fun z => bad ((h true).2.mp z))
        (by simp [clears,charges,V1.Direction.buy])⟩
  | read found body =>
    apply False.elim
    apply quiet
    simp only [LPCall.noTrade,List.mem_cons,List.not_mem_nil,or_false]
    rintro (rfl|rfl|rfl|rfl) <;> cases found <;> contradiction
  | _ => exact False.elim (quiet (by simp [LPCall.noTrade]))

/-- Neither column can silently cancel. Fees vanish exactly in the
    absence of trades. Rounding vanishes exactly when every individual
    quote or LP lot is integral under the protocol's rounding rule. -/
theorem Activity.columns (h : Activity s qs u) (pre : Valid s)
    (finish : 0 < S u) (continuous : Unbroken qs) :
    let summary := (mark s).account qs
    (summary.fees = 0 ↔ ∀ q ∈ qs, q.noTrade) ∧
    (summary.rounding = 0 ↔ (mark s).integralPath qs = true) := by
  induction h with
  | nil => simp [account,integralPath]
  | @cons s t u q rest rs out static spec ok tail ih =>
    have user : q.sender < 2^160 := by simpa [Ty.fits] using spec.2.1
    obtain ⟨_,step,_⟩ := (success_iff pre user).mp ⟨spec,ok⟩
    have suffix : Unbroken rest := fun x mem => continuous x (List.mem_cons_of_mem _ mem)
    have next := (step.solved pre).1
    have mid := (tail.epoch next finish suffix).1
    have live := ((Activity.cons spec ok tail).epoch pre finish continuous).1
    have row : ((mark s).entry q).result = mark t := (step.entry pre).1
    obtain ⟨firstCost,firstDust⟩ := step.columns pre live mid
    obtain ⟨restCost,restDust⟩ := ih next finish suffix
    have book := tail.attribution next finish suffix
    have start : (mark s).weight ≠ 0 := Nat.ne_of_gt (Nat.pow_pos live)
    have scale : (mark u).weight * ((mark t).account rest).scale ≠ 0 :=
      Nat.ne_of_gt (Nat.mul_pos (Nat.pow_pos finish) book.positive)
    have zero {x y : Nat} :
        x * ((mark u).weight * ((mark t).account rest).scale) + y * (mark s).weight = 0 ↔
          x = 0 ∧ y = 0 := by
      rw [Nat.add_eq_zero_iff,Nat.mul_eq_zero (n := x),Nat.mul_eq_zero (n := y)]
      simp only [scale,start,or_false]
    simp only [account,combine,integralPath,row,book.last,zero,restCost,restDust,
      Bool.and_eq_true,List.forall_mem_cons]
    exact ⟨and_congr_left' firstCost,and_congr_left' firstDust⟩

-- Equal output at an integral quote. Only buyB rounds up the input.
example :
    let start := Mark.mk 2000 (1000 + v1NetPermille) 2000
    let swap := start.entry ⟨"swapA",[2000,v1NetPermille],17⟩
    let buy := start.entry ⟨"buyB",[v1NetPermille,2001],17⟩
    swap.result = ⟨4000,1000,2000⟩ ∧ 0 < swap.fees ∧ swap.rounding = 0 ∧
    buy.result = ⟨4001,1000,2000⟩ ∧ 0 < buy.fees ∧ 0 < buy.rounding := by decide +kernel

-- Mint and immediately burn one LP share. Both roundings go into
-- the second reserve and their combined effect is exactly one unit.
example :
    let start := Mark.mk 2000 1997 2000
    let book := start.account [⟨"provide",[1,1,1],17⟩,⟨"remove",[1,1,0],17⟩]
    book.result = ⟨2000,1998,2000⟩ ∧ book.fees = 0 ∧
    book.rounding * 2000 = 1000 * book.scale * start.weight * book.result.weight := by
  decide +kernel

end FormalEVM.DSL.Examples.Liquidity

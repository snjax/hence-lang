import FormalEVM.DSL.Examples.LiquidityGrowth

namespace FormalEVM.DSL.Examples.Liquidity

namespace Mark

/-- A test for strict growth over an entire epoch interval. Evaluate on
    the *same* reference mark for every request, including later joins.
    The first nonzero remainder or trade forces strict growth forever
    within the epoch. No intermediate states are needed for this test. -/
def charges (a : Mark) (q : LPCall) : Bool :=
  let m := q.args.head?.getD 0
  decide (q.name ∈ ["swapA","swapB","buyA","buyB"] ∨
    (q.name = "provide" ∨ q.name = "remove") ∧
      ((a.x*m) % a.supply ≠ 0 ∨ (a.y*m) % a.supply ≠ 0))

theorem charges_iff (a : Mark) (q : LPCall) : a.charges q = true ↔ ¬a.Neutral q := by
  simp only [charges,decide_eq_true_eq,Neutral,LPCall.noTrade,Integral,Nat.dvd_iff_mod_eq_zero]
  grind

/-- The only transitions across supply zero. Seeding fixes the initial
    rate of an entirely new epoch, independent of the previous one. -/
def Boundary (a : Mark) (q : LPCall) (b : Mark) : Prop :=
  (q.name = "seed" ↔ a.supply = 0 ∧ 0 < b.supply) ∧
  (0 < a.supply ∧ b.supply = 0 ↔ q.name = "remove" ∧ q.args.head? = some a.supply) ∧
  (q.name = "seed" → ∃ x y, q.args = [x,y] ∧ b = ⟨x,y,x⟩ ∧ 0 < x ∧ 0 < y)

structure Report (a : Mark) (qs : List LPCall) (b : Mark) : Prop where
  before : a.supply = 0 → a.Vacant
  after : b.supply = 0 → b.Vacant
  untouched : qs = [] → b = a
  boundary : ∀ q, qs = [q] → a.Boundary q b
  epoch : Unbroken qs → b.Active → a.Active ∧ a.Preserved b ∧
    (a.Higher b ↔ qs.any a.charges = true) ∧ (¬a.Higher b → a.Flat b)

end Mark

variable {s t u : State} {q : LPCall} {qs : List LPCall} {lp : Nat}
  {name : String} {args : List Nat} {static : Bool} {rs : List Reply} {p : Plan}

theorem Success.boundary (step : Success s lp name args static rs p t) (pre : Valid s) :
    (mark s).Boundary ⟨name,args,lp⟩ (mark t) := by
  cases step with
  | @seed x y _ _ vacant a b =>
    exact ⟨iff_of_true rfl ⟨vacant,a⟩,
      iff_of_false (fun h => Nat.ne_of_gt h.1 vacant) (fun h => (by decide : "seed" ≠ "remove") h.1),
      fun _ => ⟨x,y,rfl,rfl,a,b⟩⟩
  | @provide m _ _ _ _ _ active =>
    simp [Mark.Boundary,mark,Liquidity.provide,resize,S,replace] at *
    omega
  | @remove m _ _ _ _ _ pos fits =>
    have enough := Nat.le_trans fits (pre.limit lp)
    simp [Mark.Boundary,mark,Liquidity.remove,resize,S,replace] at enough ⊢
    omega
  | transfer =>
    simp [Mark.Boundary,mark,Liquidity.transfer,move,credit,replace,S]
    omega
  | swap d | buy d =>
    cases d <;> simp [Mark.Boundary,mark,V1.Direction.swap,V1.Direction.buy,V1.Direction.update,
      V1.Direction.input,V1.Direction.output,credit,replace,S] <;> omega
  | read found body =>
    have fresh : name ≠ "seed" := by rintro rfl; cases found; contradiction
    have exit : name ≠ "remove" := by rintro rfl; cases found; contradiction
    simp [Mark.Boundary,fresh,exit]
    omega

theorem Valid.vacant (h : Valid s) (zero : (mark s).supply = 0) : (mark s).Vacant :=
  h.status.resolve_right fun live => Nat.ne_of_gt live.1 zero

namespace Activity

theorem valid (h : Activity s qs t) (pre : Valid s) : Valid t := by
  induction h with
  | nil => exact pre
  | @cons s t u q rest rs out static spec ok _ ih =>
    have user : q.sender < 2^160 := by simpa [Ty.fits] using spec.2.1
    obtain ⟨_,step,_⟩ := (success_iff pre user).mp ⟨spec,ok⟩
    exact ih (step.solved pre).1

theorem split {as bs : List LPCall} (h : Activity s (as ++ bs) u) :
    ∃ t, Activity s as t ∧ Activity t bs u := by
  induction as generalizing s with
  | nil => exact ⟨_,.nil _,h⟩
  | cons _ _ ih =>
    cases h with
    | cons spec ok rest =>
      obtain ⟨t,a,b⟩ := ih rest
      exact ⟨t,.cons spec ok a,b⟩

theorem edge (h : Activity s [q] t) (pre : Valid s) : (mark s).Boundary q (mark t) := by
  cases h with
  | cons spec ok rest =>
    cases rest
    have user : q.sender < 2^160 := by simpa [Ty.fits] using spec.2.1
    obtain ⟨_,step,_⟩ := (success_iff pre user).mp ⟨spec,ok⟩
    exact step.boundary pre

/-- A live final state and absence of successful reseeds suffice for
    exact monotonicity. In particular no retained LP lot is assumed. -/
theorem epoch (h : Activity s qs u) (pre : Valid s) (finish : 0 < S u)
    (continuous : Mark.Unbroken qs) : 0 < S s ∧ (mark s).Change qs (mark u) := by
  induction h with
  | nil => exact ⟨finish,.exact (by simp [Mark.Exact]) (.refl _)⟩
  | @cons s t u q rest rs out static spec ok tail ih =>
    have user : q.sender < 2^160 := by simpa [Ty.fits] using spec.2.1
    obtain ⟨_,step,_⟩ := (success_iff pre user).mp ⟨spec,ok⟩
    have suffix : Mark.Unbroken rest := fun x mem => continuous x (List.mem_cons_of_mem _ mem)
    obtain ⟨mid,after⟩ := ih (step.solved pre).1 finish suffix
    have start : 0 < S s := Nat.pos_of_ne_zero fun zero =>
      continuous q (by simp) ((step.boundary pre).1.mpr ⟨zero,mid⟩)
    exact ⟨start,(step.change pre start mid).cons after start mid finish⟩

theorem continuous_iff (h : Activity s qs t) (pre : Valid s) (finish : 0 < S t) :
    Mark.Unbroken qs ↔
      ∀ as bs u, qs = as ++ bs → Activity s as u → Activity u bs t → 0 < S u := by
  constructor
  · rintro free as bs u rfl prior next
    exact (next.epoch (prior.valid pre) finish fun q mem => free q (List.mem_append_right _ mem)).1
  · intro every q mem seed
    obtain ⟨as,bs,parts⟩ := List.append_of_mem mem
    obtain ⟨mid,prior,next⟩ := split (as := as) (bs := q :: bs) (parts ▸ h : Activity s (as ++ q::bs) t)
    have live := every as _ mid parts prior next
    have ready := prior.valid pre
    cases next with
    | cons spec ok _ =>
      have user : q.sender < 2^160 := by simpa [Ty.fits] using spec.2.1
      obtain ⟨_,step,_⟩ := (success_iff ready user).mp ⟨spec,ok⟩
      exact Nat.ne_of_gt live ((step.boundary ready).1.mp seed).1

theorem report (h : Activity s qs t) (pre : Valid s) : (mark s).Report qs (mark t) := by
  refine ⟨pre.vacant,(h.valid pre).vacant,?_,?_,?_⟩
  · rintro rfl
    cases h
    rfl
  · rintro q rfl
    exact h.edge pre
  · intro free finish
    obtain ⟨live,change⟩ := h.epoch pre finish free
    refine ⟨live,change.preserved,?_,?_⟩
    · simp only [List.any_eq_true,Mark.charges_iff,change.strict]
    · intro weak
      cases change with
      | exact _ flat => exact flat
      | gain _ lt => exact False.elim (weak lt)

end Activity

end FormalEVM.DSL.Examples.Liquidity

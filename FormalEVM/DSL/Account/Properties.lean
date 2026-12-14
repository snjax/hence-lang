import FormalEVM.DSL.Account.Committed
import FormalEVM.DSL.Cell.Mean

/- Public DSL properties. Reachability is about success of the specified
   sequence of ABI updates. Gas and concrete storage play no part here. -/
namespace FormalEVM.DSL.Account

variable {c : Contract} {slot v u : String} {g : Bool} {expr : Expr}
  {start t : State} {sender who d x y n : Nat} {ys zs : List (Nat × Nat)}

theorem meanPrecise (shape : Shape c slot v u (Cell.Mean.formula d) g)
    (divisor : 2 ≤ d) : Precise c := by
  refine shape.precise (.inr ?_)
  intro x y n left right value
  obtain ⟨eq,lt⟩ := Cell.output_iff.mp (Cell.Mean.computes divisor left right)
  rw [eq] at value
  cases value
  exact lt

theorem Committed.fit (h : Committed c u start ys t)
    (shape : Shape c slot v u expr g) (who : Nat)
    (initial : start (.field slot who) < 2^256) : t (.field slot who) < 2^256 := by
  induction h with
  | nil => exact initial
  | @write s t ys sender y n static out prior input step ok ih =>
    obtain ⟨_,eq,_,value,rfl⟩ := shape.effect step ok
    cases eq
    by_cases same : sender = who
    · subst sender
      simpa [put] using Cell.fits value
    · simpa [put,Ne.symm same] using ih

theorem Committed.extend (history : Committed c u start ys t)
    (shape : Shape c slot v u expr g) (user : sender < 2^160) (input : y < 2^256)
    (value : expr.output .uint {args := [t (.field slot sender),y]} = some n) :
    Committed c u start (ys ++ [(sender,y)]) (put t slot sender n) := by
  apply history.write (out := { result := .success n }) (static := false) input _ rfl
  rw [update shape (decide_eq_true user) (decide_eq_true input)]
  simp [after,Cell.success value]

theorem mem_stream : y ∈ stream who ys ↔ (who,y) ∈ ys := by
  rw [stream,List.mem_filterMap]
  constructor
  · rintro ⟨⟨sender,n⟩,member,hit⟩
    by_cases eq : sender = who <;> simp [eq] at hit
    subst sender n
    exact member
  · intro mem
    exact ⟨(who,y),mem,by simp⟩

/-- Exact feasibility criterion for partial arithmetic, including nested
    subtraction, division by zero and overflow of a returned value. -/
theorem reachable (shape : Shape c slot v u expr g) :
    (∃ t, Committed c u start ys t) ↔
      (∀ p ∈ ys, p.1 < 2^160 ∧ p.2 < 2^256) ∧
      ∀ who, ((stream who ys).foldl (Cell.accumulate expr)
        (some (start (.field slot who)))).isSome = true := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨h.arguments, fun who => by rw [h.fold shape]; rfl⟩
  generalize rev : ys.reverse = rs
  have eq : ys = rs.reverse := by simp [←rev]
  clear rev
  subst ys
  induction rs with
  | nil => exact fun _ => ⟨_,.nil⟩
  | cons p rs ih =>
    obtain ⟨sender,y⟩ := p
    rw [List.reverse_cons]
    rintro ⟨wire,all⟩
    have ready := wire (sender,y) (by simp)
    obtain ⟨s,prior⟩ := ih ⟨fun p h => wire p (List.mem_append_left _ h), by
      intro who
      have hw := all who
      rw [stream_snoc,List.foldl_append] at hw
      by_cases same : sender = who
      · cases he : (stream who rs.reverse).foldl (Cell.accumulate expr)
            (some (start (.field slot who))) with
        | none => simp [he,Cell.accumulate,same] at hw
        | some => rfl
      · simpa [same] using hw⟩
    have hw := all sender
    rw [stream_snoc,List.foldl_append,prior.fold shape] at hw
    simp [Cell.accumulate] at hw
    obtain ⟨n,value⟩ := Option.isSome_iff_exists.mp hw
    exact ⟨_,prior.extend shape ready.1 ready.2 value⟩

/-- If one schedule succeeds then every merge of the same per-owner
    streams succeeds and reaches the very same store. -/
theorem Committed.reorder (h : Committed c u start ys t)
    (shape : Shape c slot v u expr g) (same : ∀ who, stream who ys = stream who zs) :
    Committed c u start zs t := by
  obtain ⟨other,alt⟩ := (reachable (start := start) (ys := zs) shape).mpr ⟨by
    rintro ⟨who,y⟩ member
    exact h.arguments (who,y) (mem_stream.mp ((same who).symm ▸ mem_stream.mpr member)), by
    intro who
    rw [←same who,h.fold shape]
    rfl⟩
  rw [h.independent alt shape same]
  exact alt

theorem Committed.sum (h : Committed c u start ys t)
    (shape : Shape c slot v u (.add (.arg 0) (.arg 1)) g) (who : Nat) :
    t (.field slot who) = start (.field slot who) + (stream who ys).sum := by
  induction h with
  | nil => simp [stream]
  | @write s t ys sender y n static out prior input step ok ih =>
    obtain ⟨_,eq,_,value,rfl⟩ := shape.effect step ok
    cases eq
    have meaning := (Cell.output_iff.mp value).1
    simp [Expr.eval] at meaning
    rw [stream_snoc]
    by_cases same : sender = who
    · subst sender
      simp [put,←meaning,ih,Nat.add_assoc]
    · simp [same,Ne.symm same,put,ih]

theorem Committed.tight (h : Committed c u start ys t)
    (shape : Shape c slot v u (Cell.Mean.formula d) g) (pos : 0 < d) (who : Nat) :
    Cell.Mean.Tight (Cell.Mean.reference d (start (.field slot who)) (stream who ys))
      (t (.field slot who)) := by
  induction h with
  | nil => simp [stream,Cell.Mean.Tight,Cell.Mean.reference]
  | @write s t ys sender y n static out prior input step ok ih =>
    obtain ⟨_,eq,_,value,rfl⟩ := shape.effect step ok
    cases eq
    have meaning := (Cell.output_iff.mp value).1
    simp [Cell.Mean.formula,Expr.eval,Nat.ne_of_gt pos] at meaning
    rw [stream_snoc]
    by_cases same : sender = who
    · subst sender
      simpa [put,←meaning,Cell.Mean.reference_snoc] using ih.step pos y
    · simpa [same,Ne.symm same,put] using ih

/-- Each account independently rounds down by strictly less than one
    unit over its entire history, relative to a rational run with no rounding. -/
theorem Committed.error (h : Committed c u start ys t)
    (shape : Shape c slot v u (Cell.Mean.formula d) g) (pos : 0 < d) (who : Nat) :
    ∃ r, (Cell.Mean.reference d (start (.field slot who)) (stream who ys)).num =
      t (.field slot who) * d^(stream who ys).length + r ∧ r < d^(stream who ys).length := by
  simpa [Cell.Mean.denominator] using (h.tight shape pos who).error

private theorem meanFold (inputs : List Nat) (divisor : 2 ≤ d) (fit : x < 2^256)
    (wire : ∀ y ∈ inputs, y < 2^256) :
    (inputs.foldl (Cell.accumulate (Cell.Mean.formula d)) (some x)).isSome = true := by
  induction inputs generalizing x with
  | nil => rfl
  | cons y inputs ih =>
    have value := Cell.Mean.computes divisor fit (wire y (by simp))
    rw [List.foldl_cons,show Cell.accumulate (Cell.Mean.formula d) (some x) y = _ from value]
    exact ih (Cell.fits value) fun n h => wire n (by simp [h])

private theorem sumFold (inputs : List Nat) (fit : x + inputs.sum < 2^256) :
    (inputs.foldl (Cell.accumulate (.add (.arg 0) (.arg 1))) (some x)).isSome = true := by
  induction inputs generalizing x with
  | nil => rfl
  | cons y inputs ih =>
    rw [List.sum_cons,←Nat.add_assoc] at fit
    have value : (Expr.add (.arg 0) (.arg 1)).output .uint {args := [x,y]} = some (x+y) :=
      Cell.output_iff.mpr ⟨by simp [Expr.eval],by omega⟩
    rw [List.foldl_cons,show Cell.accumulate (.add (.arg 0) (.arg 1)) (some x) y = _ from value]
    exact ih fit

private theorem empty_stream (wire : ∀ p ∈ ys, p.1 < 2^160 ∧ p.2 < 2^256)
    (bad : ¬ who < 2^160) : stream who ys = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  exact fun y member => bad (wire (who,y) (mem_stream.mp member)).1

/-- The averaged update is total on wire values, even when the
    *intermediate* sum does not fit in a word. -/
theorem reachableMean (shape : Shape c slot v u (Cell.Mean.formula d) g)
    (divisor : 2 ≤ d) (initial : ∀ who, who < 2^160 → start (.field slot who) < 2^256) :
    (∃ t, Committed c u start ys t) ↔ ∀ p ∈ ys, p.1 < 2^160 ∧ p.2 < 2^256 := by
  rw [reachable shape]
  refine ⟨And.left,fun wire => ⟨wire,?_⟩⟩
  intro who
  by_cases valid : who < 2^160
  · exact meanFold _ divisor (initial who valid) fun y h => (wire (who,y) (mem_stream.mp h)).2
  · simp [empty_stream wire valid]

/-- For a checked or unguarded sum, all updates commit exactly when
    *each* owner's cumulative amount fits. Only the last total matters. -/
theorem reachableSum (shape : Shape c slot v u (.add (.arg 0) (.arg 1)) g)
    (initial : ∀ who, who < 2^160 → start (.field slot who) < 2^256) :
    (∃ t, Committed c u start ys t) ↔
      (∀ p ∈ ys, p.1 < 2^160 ∧ p.2 < 2^256) ∧
      ∀ who, who < 2^160 → start (.field slot who) + (stream who ys).sum < 2^256 := by
  constructor
  · rintro ⟨t,h⟩
    refine ⟨h.arguments,fun who valid => ?_⟩
    rw [←h.sum shape]
    exact h.fit shape who (initial who valid)
  · rintro ⟨wire,ok⟩
    refine (reachable shape).mpr ⟨wire,fun who => ?_⟩
    by_cases valid : who < 2^160
    · exact sumFold _ (ok who valid)
    · simp [empty_stream wire valid]

/-- Addition is commutative even *within* an owner's stream. Reordering
    preserves feasibility and final state, not intermediate return values. -/
theorem Committed.permuteSum (h : Committed c u start ys t)
    (shape : Shape c slot v u (.add (.arg 0) (.arg 1)) g)
    (initial : ∀ who, who < 2^160 → start (.field slot who) < 2^256)
    (order : ys.Perm zs) : Committed c u start zs t := by
  have sums (who : Nat) : (stream who ys).sum = (stream who zs).sum := by
    unfold stream
    exact (order.filterMap _).sum_nat
  obtain ⟨wire,bounds⟩ := (reachableSum shape initial).mp ⟨t,h⟩
  obtain ⟨other,alt⟩ := (reachableSum (ys := zs) shape initial).mpr ⟨
    fun p member => wire p (order.mem_iff.mpr member),
    fun who valid => (sums who) ▸ bounds who valid⟩
  have eq : t = other := by
    funext k
    by_cases owned : ∃ who, k = .field slot who
    · obtain ⟨who,rfl⟩ := owned
      rw [h.sum shape,alt.sum shape,sums]
    · exact (h.frame shape fun p _ => fun e => owned ⟨p.1,e⟩).trans
        (alt.frame shape fun p _ => fun e => owned ⟨p.1,e⟩).symm
  rw [eq]
  exact alt

end FormalEVM.DSL.Account

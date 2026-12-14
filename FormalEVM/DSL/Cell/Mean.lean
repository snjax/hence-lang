import FormalEVM.DSL.Cell
import FormalEVM.DSL.Attempt

/- Independent second-level properties for the specification
   x := floor ((x+y)/d), d ≥ 2. The reference never rounds.
   Neither the arithmetic nor the history imports an EVM model. -/
namespace FormalEVM.DSL.Cell.Mean

def formula (d : Nat) := Expr.div (.add (.arg 0) (.arg 1)) (.lit d)

/-- Exact, unreduced numerator and denominator. A step adds a whole
    input to this rational, then divides the result by d. -/
structure Exact where
  num : Nat
  den : Nat

def Exact.step (d : Nat) (q : Exact) (y : Nat) : Exact :=
  ⟨q.num + y*q.den,d*q.den⟩

def reference (d x : Nat) (ys : List Nat) : Exact :=
  ys.foldl (Exact.step d) ⟨x,1⟩

/-- The exact state lies in [actual, actual+1), measured in base units. -/
def Tight (q : Exact) (actual : Nat) : Prop :=
  actual*q.den ≤ q.num ∧ q.num < (actual+1)*q.den

variable {d x y m k : Nat} {q : Exact} {ys : List Nat}

theorem Tight.step (h : Tight q x) (pos : 0 < d) (y : Nat) :
    Tight (Exact.step d q y) ((x+y)/d) := by
  have lower := Nat.mul_le_mul_right q.den (Nat.div_mul_le_self (x+y) d)
  have upper := Nat.mul_le_mul_right q.den (Nat.lt_mul_div_succ (x+y) pos)
  rw [Nat.succ_mul,Nat.add_mul] at upper
  rw [Nat.add_mul] at lower
  change (x+y)/d*(d*q.den) ≤ q.num+y*q.den ∧
    q.num+y*q.den < ((x+y)/d+1)*(d*q.den)
  rw [←Nat.mul_assoc,←Nat.mul_assoc, Nat.mul_comm ((x+y)/d+1) d]
  unfold Tight at h
  rw [Nat.add_mul,Nat.one_mul] at h
  omega

theorem Tight.exact (h : Tight q x) : x = q.num/q.den := by
  obtain ⟨lower,upper⟩ := h
  have pos : 0 < q.den := Nat.pos_of_ne_zero fun zero => by simp [zero] at upper
  have small := (Nat.div_lt_iff_lt_mul pos).mpr upper
  have large := (Nat.le_div_iff_mul_le pos).mpr lower
  omega

theorem Tight.error (h : Tight q x) :
    ∃ r, q.num = x*q.den + r ∧ r < q.den := by
  unfold Tight at h
  rw [Nat.add_mul,Nat.one_mul] at h
  exact ⟨q.num - x*q.den,by omega,by omega⟩

theorem reference_snoc (d x y : Nat) (ys : List Nat) :
    reference d x (ys ++ [y]) = Exact.step d (reference d x ys) y := by
  simp [reference]

theorem denominator (d x : Nat) (ys : List Nat) :
    (reference d x ys).den = d ^ ys.length := by
  suffices all : ∀ q, (ys.foldl (Exact.step d) q).den = d ^ ys.length * q.den by
    simpa [reference] using all ⟨x,1⟩
  induction ys with
  | nil => simp
  | cons y ys ih => simp [ih,Exact.step,Nat.pow_succ,Nat.mul_assoc]


variable {c : Contract} {slot viewName updateName name : String}
  {s t start : State} {sender : Nat} {static guarded : Bool}
  {out : Outcome} {args : List Nat}

theorem computes (divisor : 2 ≤ d) (left : x < 2^256) (right : y < 2^256) :
    (formula d).output .uint {args := [x,y]} = some ((x+y)/d) := by
  apply output_iff.mpr
  constructor
  · simp [formula,Expr.eval,show d ≠ 0 by omega]
  · apply (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr
    exact Nat.lt_of_lt_of_le (by omega) (Nat.mul_le_mul_left (2^256) divisor)

theorem write (shape : Shape c slot viewName updateName (formula d) guarded)
    (divisor : 2 ≤ d) (hs : Ty.address.fits sender = true)
    (fit : s (.scalar slot) < 2^256) (hy : y < 2^256) :
    let n := (s (.scalar slot) + y)/d
    c.admits updateName {args := [y],sender,read := s} [] out t ↔
      out = {result := .success n} ∧ t = put s slot n := by
  rw [update shape hs (show Ty.uint.fits y = true by simpa [Ty.fits] using hy)]
  simp [after,success (computes divisor fit hy)]

/-- Inputs come from successful public update calls. Views, reverted and
    malformed requests are retained as steps, with no reference-state change. -/
def accepted (updateName name : String) (args : List Nat) (out : Outcome) : List Nat :=
  match out.result with
  | .success _ => if name = updateName then args else []
  | .failure _ => []

inductive History (c : Contract) (updateName : String) (start : State) :
    List Nat → State → Prop
  | nil : History c updateName start [] start
  | call {s t : State} {ys args : List Nat} {sender : Nat} {static : Bool}
      {name : String} {out : Outcome} :
      History c updateName start ys s →
      c.admits name {args,sender,read := s,static} [] out t →
      History c updateName start (ys ++ accepted updateName name args out) t

private theorem called {method : Method} {n : Nat}
    (run : c.admits name {args,sender,read := s,static} [] out t)
    (found : c.method name = some method) (ok : out.result = .success n) :
    method.toSignature.accepts args = true := by
  have h := run.2.2.2
  rw [found] at h
  obtain ⟨p,invoked,rfl,_⟩ := h
  cases choice : method.toSignature.accepts args with
  | true => rfl
  | false =>
    simp [Method.execute,choice] at invoked
    subst p
    contradiction

private theorem single {u slot : String} {e : Expr}
    (inputs : (setter slot u e guarded).toSignature.accepts args = true) :
    ∃ y, args = [y] ∧ Ty.uint.fits y = true := by
  match args with
  | [] | _ :: _ :: _ => simp [Signature.accepts,setter] at inputs
  | [y] => exact ⟨y,rfl,by simpa [Signature.accepts,setter] using inputs⟩



theorem classify (shape : Shape c slot viewName updateName (formula d) guarded)
    (run : c.admits name {args,sender,read := s,static} [] out t) :
    (accepted updateName name args out = [] ∧ t = s) ∨
    (∃ y, accepted updateName name args out = [y] ∧
      t = put s slot ((s (.scalar slot) + y)/d) ∧ t (.scalar slot) < 2^256 ∧
      out = {result := .success (t (.scalar slot))}) := by
  cases ok : out.result with
  | failure why => exact .inl ⟨by simp [accepted,ok],(Contract.rollback run ok).1⟩
  | success n =>
    by_cases set : name = updateName
    · subst name
      obtain ⟨y,rfl,hy⟩ := single (called run shape.set ok)
      obtain ⟨rfl,rfl⟩ := (update shape run.2.1 hy).mp run
      have evaluated : (formula d).output .uint {args := [s (.scalar slot),y]} = some n := by
        cases val : (formula d).output .uint {args := [s (.scalar slot),y]} with
        | none =>
          rcases failure val static guarded with why|⟨_,_,_,why⟩ <;> rw [why] at ok <;>
            contradiction
        | some m =>
          rw [success val] at ok
          cases static <;> simp at ok
          exact congrArg some ok
      have exactValue := (output_iff.mp evaluated).1
      by_cases zero : d = 0
      · simp [formula,Expr.eval,zero] at exactValue
      have value : (s (.scalar slot)+y)/d = n := by
        simpa [formula,Expr.eval,zero] using exactValue
      rw [success evaluated] at ok
      cases static with
      | true => contradiction
      | false =>
        refine .inr ⟨y,?_⟩
        simp [accepted,after,success evaluated,put,value,fits evaluated]
    · left
      refine ⟨by simp [accepted,ok,set],?_⟩
      by_cases view : name = viewName
      · subst name
        exact ((Contract.admits_pure_iff shape.valid shape.get rfl
          (called run shape.get ok) run.2.1 (shape.invariant s)).mp run).2
      have absent : c.method name = none := by
        simp [Contract.method,shape.methods,getter,setter,Ne.symm view,Ne.symm set]
      have h := run.2.2.2
      rw [absent] at h
      exact h.2.2.symm

/-- Stronger than a per-call rounding guarantee. There is exactly one
    truncation relative to the entire unrounded history, regardless of
    how many intermediate updates were truncated. -/
theorem History.tight (h : History c updateName start ys t)
    (shape : Shape c slot viewName updateName (formula d) guarded) (pos : 0 < d) :
    Tight (reference d (start (.scalar slot)) ys) (t (.scalar slot)) := by
  induction h with
  | nil => simp [Tight,reference]
  | call _ run ih =>
    rcases classify shape run with ⟨empty,rfl⟩|⟨y,one,rfl,_⟩
    · simpa [empty] using ih
    · rw [one,reference_snoc]
      simpa [put] using ih.step pos y

theorem History.error (h : History c updateName start ys t)
    (shape : Shape c slot viewName updateName (formula d) guarded) (pos : 0 < d) :
    ∃ r, (reference d (start (.scalar slot)) ys).num =
      t (.scalar slot) * d ^ ys.length + r ∧ r < d ^ ys.length := by
  simpa [denominator] using (h.tight shape pos).error



theorem History.fits (h : History c updateName start ys t)
    (shape : Shape c slot viewName updateName (formula d) guarded)
    (fit : start (.scalar slot) < 2^256) : t (.scalar slot) < 2^256 := by
  induction h with
  | nil => exact fit
  | call _ run ih =>
    rcases classify shape run with ⟨_,rfl⟩|⟨_,_,_,ok,_⟩
    · exact ih
    · exact ok

/-- No restriction to accidental successful traces. Every list of ABI
    inputs is realizable by mutable calls from any representable state. -/
theorem progress (shape : Shape c slot viewName updateName (formula d) guarded)
    (divisor : 2 ≤ d) (fit : start (.scalar slot) < 2^256)
    (inputs : ∀ y ∈ ys, y < 2^256) :
    ∃ t, History c updateName start ys t := by
  suffices more : ∀ (tail : List Nat), (∀ y ∈ tail, y < 2^256) →
      ∀ (previous : List Nat) (s : State), History c updateName start previous s →
        ∃ t, History c updateName start (previous ++ tail) t by
    exact more ys inputs [] start .nil
  intro tail
  induction tail with
  | nil => exact fun _ _ s h => ⟨s,by simpa using h⟩
  | cons y tail ih =>
    intro valid previous s h
    have call := (write shape divisor (sender := 1) (by decide) (h.fits shape fit)
      (valid y (by simp))).mpr ⟨rfl,rfl⟩
    have step := h.call call
    simp [accepted] at step
    simpa using ih (fun a ha => valid a (List.mem_cons_of_mem _ ha)) _ _ step

/-- A pair of successful writes has exactly the same value as the
    closed rational formula with a single division at the end. -/
theorem two {first second : Outcome} {a b u v : Nat} {s₁ : State}
    (shape : Shape c slot viewName updateName (formula d) guarded) (pos : 0 < d)
    (one : c.admits updateName {args := [a],sender := u,read := s} [] first s₁)
    (two : c.admits updateName {args := [b],sender := v,read := s₁} [] second t)
    (yes : ∃ n, first.result = .success n) (again : ∃ n, second.result = .success n) :
    t (.scalar slot) = (s (.scalar slot)+a+b*d)/(d*d) ∧
      second = {result := .success (t (.scalar slot))} := by
  obtain ⟨_,ha⟩ := yes
  obtain ⟨_,hb⟩ := again
  have steps := (History.call (updateName := updateName) .nil one).call two
  simp [accepted,ha,hb] at steps
  refine ⟨by simpa [reference,Exact.step] using (steps.tight shape pos).exact,?_⟩
  rcases classify shape two with ⟨bad,_⟩|⟨_,_,_,_,ok⟩
  · simp [accepted,hb] at bad
  · exact ok

/-- Exact error spectrum at every length. Each base-d digit is a valid
    input that leaves the stored value zero but contributes its weight
    to the unrounded reference. In particular both endpoints 0 and
    (d^k - 1)/d^k of the finite-length interval are attained. -/
theorem attainable (shape : Shape c slot viewName updateName (formula d) guarded)
    (divisor : 2 ≤ d) (wire : d ≤ 2^256) (limit : m < d^k) :
    ∃ ys, ys.length = k ∧ History c updateName empty ys empty ∧
      (reference d 0 ys).num = m := by
  induction k generalizing m with
  | zero =>
    have zero : m = 0 := by simpa using limit
    exact ⟨[],rfl,.nil,zero.symm⟩
  | succ k ih =>
    have pos : 0 < d^k := Nat.pow_pos (by omega)
    let y := m / d^k
    have digit : y < d := (Nat.div_lt_iff_lt_mul pos).mpr
      (by rw [Nat.mul_comm,←Nat.pow_succ]; exact limit)
    obtain ⟨ys,len,prior,low⟩ := ih (Nat.mod_lt m pos)
    have call := (write shape divisor (sender := 1) (s := empty) (by decide) (by simp [empty])
      (Nat.lt_of_lt_of_le digit wire)).mpr ⟨rfl,rfl⟩
    have unchanged : put empty slot 0 = empty := by
      funext k
      simp [put,empty]
    have step := prior.call call
    have zero : (empty (.scalar slot)+y)/d = 0 := by
      simpa [empty] using Nat.div_eq_of_lt digit
    simp [accepted,zero,unchanged] at step
    refine ⟨ys ++ [y],by simp [len],step,?_⟩
    rw [reference_snoc]
    simp only [Exact.step,low,denominator,len]
    rw [Nat.mul_comm y]
    exact Nat.mod_add_div m (d^k)



theorem spectrum (shape : Shape c slot viewName updateName (formula d) guarded)
    (divisor : 2 ≤ d) (wire : d ≤ 2^256) (k r : Nat) :
    (∃ ys t, ys.length = k ∧ History c updateName empty ys t ∧
      (reference d 0 ys).num = t (.scalar slot) * d^k + r) ↔ r < d^k := by
  constructor
  · rintro ⟨ys,t,rfl,h,same⟩
    obtain ⟨z,eq,small⟩ := h.error shape (by omega)
    change (reference d 0 ys).num = _ at eq
    rw [same] at eq
    rw [Nat.add_left_cancel eq]
    exact small
  · intro limit
    obtain ⟨ys,len,h,value⟩ := attainable shape divisor wire limit
    exact ⟨ys,empty,len,h,by simp [empty,value]⟩

/-- No nonnegative rational bound a/b strictly below one works for
    all history lengths. These witnesses start and end in empty state. -/
theorem sharp (shape : Shape c slot viewName updateName (formula d) guarded)
    (divisor : 2 ≤ d) (wire : d ≤ 2^256) (a b : Nat) (less : a < b) :
    ∃ ys, History c updateName empty ys empty ∧
      a * (reference d 0 ys).den < b * (reference d 0 ys).num := by
  have big : b < d^b := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_left divisor b)
  obtain ⟨ys,len,h,value⟩ := attainable (k := b) (m := d^b - 1) shape divisor wire (by omega)
  refine ⟨ys,h,?_⟩
  rw [denominator,len,value]
  have cmp := Nat.mul_le_mul_right (d^b) (show a+1 ≤ b from less)
  rw [Nat.add_mul,Nat.one_mul] at cmp
  have split : b*(d^b-1)+b = b*d^b := by
    rw [←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ d^b)]
  omega


end FormalEVM.DSL.Cell.Mean

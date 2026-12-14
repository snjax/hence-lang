import FormalEVM.DSL.Cell.Committed
import FormalEVM.DSL.Cell.Precision
import FormalEVM.DSL.Syntax

namespace FormalEVM.DSL.Examples
open scoped FormalEVM.DSL.Syntax

/- Use the same source as the compiler. The following shape is checked
   against every declaration in the resulting contract. -/
open Lean Elab Command in
run_cmd
  let source := include_str "../../../examples/smoothing/Smoother.fem"
  match Parser.runParserCategory (← getEnv) `command source with
  | .ok stx =>
    match stx with
    | `(contract $_:ident { $_:fItem* }) => elabCommand stx
    | _ => throwError "expected one DSL contract"
  | .error why => throwError why

namespace Smoother
open Cell (Committed)
open Cell.Mean (Exact)

def formula : Expr := .div (.add (.arg 0) (Cell.Mean.formula 2)) (.lit 2)

theorem shape : Cell.Shape Smoother "level" "current" "observe" formula :=
  by decide +kernel

abbrev level (s : State) := s (.scalar "level")
def step (x y : Nat) := (3*x+y) / 4

variable {x y n sender : Nat} {static : Bool} {start s t : State} {ys : List Nat} {out : Outcome}

/-- Two nested averages implement one quarter-weight observation with
    precisely one mathematical floor. Both inputs may be full uint256s. -/
theorem fused (x y : Nat) : (x + (x+y)/2)/2 = step x y := by unfold step; omega

theorem between (x y : Nat) : min x y ≤ step x y ∧ step x y ≤ max x y := by
  unfold step
  omega

theorem monotone {a b : Nat} (left : a ≤ x) (right : b ≤ y) :
    step a b ≤ step x y := by unfold step; omega

/-- Quantization is asymmetric. A rise of at most three units disappears,
    while a fall by a single unit already moves the stored value. -/
theorem stationary (x y : Nat) : step x y = x ↔ x ≤ y ∧ y < x+4 := by unfold step; omega

theorem computes (left : x < 2^256) (right : y < 2^256) :
    formula.output .uint {args := [x,y]} = some (step x y) := by
  apply Cell.output_iff.mpr
  exact ⟨by simp [formula,Cell.Mean.formula,Expr.eval,fused],
    Nat.lt_of_le_of_lt (between x y).2 (by omega)⟩

theorem precise : Cell.Precise Smoother := by
  refine shape.precise (.inr ?_)
  intro a b n left right value
  obtain ⟨eq,lt⟩ := Cell.output_iff.mp (computes left right)
  rw [eq] at value
  cases value
  exact lt

theorem observe (caller : Ty.address.fits sender = true)
    (fit : level s < 2^256) (word : y < 2^256) :
    Smoother.admits "observe" {args := [y],sender,read := s,static} [] out t ↔
      if static then out = {result := .failure .staticViolation} ∧ t = s
      else out = {result := .success (step (level s) y)} ∧
        t = Cell.put s "level" (step (level s) y) := by
  have input : Ty.uint.fits y = true := by simpa [Ty.fits] using word
  rw [Cell.update shape caller input]
  unfold level at *
  cases static <;> simp [Cell.after,Cell.success (computes fit word)]

/-- The reference keeps every fractional part. -/
def smooth (q : Exact) (y : Nat) : Exact := ⟨3*q.num+y*q.den,4*q.den⟩

def reference (x : Nat) (ys : List Nat) : Exact := ys.foldl smooth ⟨x,1⟩

theorem append (x y : Nat) (ys : List Nat) :
    reference x (ys ++ [y]) = smooth (reference x ys) y := by simp [reference]

theorem denominator (x : Nat) (ys : List Nat) : (reference x ys).den = 4 ^ ys.length := by
  suffices all : ∀ q, (ys.foldl smooth q).den = 4 ^ ys.length * q.den by
    simpa [reference] using all ⟨x,1⟩
  induction ys with
  | nil => simp
  | cons y ys ih => simp [ih,smooth,Nat.pow_succ,Nat.mul_assoc]

/-- Clearing denominators, the error after k observations is between zero
    and 3*(4^k-3^k). Keeping the 3^k term makes this sharp at finite k. -/
def Envelope (x : Nat) (ys : List Nat) (n : Nat) :=
  n * 4^ys.length ≤ (reference x ys).num ∧
  (reference x ys).num + 3 * 3^ys.length ≤ (n+3) * 4^ys.length

theorem Envelope.next (h : Envelope x ys n) (y : Nat) :
    Envelope x (ys ++ [y]) (step n y) := by
  have lo := Nat.mul_le_mul_right (4^ys.length) (show step n y * 4 ≤ 3*n+y by unfold step; omega)
  have hi := Nat.mul_le_mul_right (4^ys.length) (show 3*n+y ≤ step n y * 4+3 by unfold step; omega)
  unfold Envelope at h ⊢
  simp only [append,smooth,denominator,List.length_append,List.length_cons,List.length_nil,
    Nat.zero_add,Nat.pow_succ',Nat.add_mul,Nat.mul_assoc] at h lo hi ⊢
  omega

theorem Envelope.error (h : Envelope x ys n) :
    ∃ r, (reference x ys).num = n * 4^ys.length + r ∧
      r ≤ 3 * (4^ys.length - 3^ys.length) ∧ r < 3 * 4^ys.length := by
  have pos : 0 < 3^ys.length := Nat.pow_pos (by decide)
  unfold Envelope at h
  rw [Nat.add_mul] at h
  exact ⟨(reference x ys).num - n * 4^ys.length,by omega,by omega,by omega⟩

theorem history (fit : level start < 2^256)
    (h : Committed Smoother "observe" start ys t) :
    level t = ys.foldl step (level start) ∧ level t < 2^256 ∧
      Envelope (level start) ys (level t) := by
  induction h with
  | nil => exact ⟨rfl,fit,by simp [Envelope,reference]⟩
  | @write s t ys sender y n static out prior word admit ok ih =>
    rw [observe admit.2.1 ih.2.1 word] at admit
    cases static with
    | true =>
      obtain ⟨rfl,_⟩ := admit
      cases ok
    | false =>
      obtain ⟨_,rfl⟩ := admit
      have value : level (Cell.put s "level" (step (level s) y)) = step (level s) y := by
        simp [level,Cell.put]
      rw [value]
      refine ⟨by simp [ih.1],?_,ih.2.2.next y⟩
      exact (Cell.output_iff.mp (computes ih.2.1 word)).2

/-- A real committed history exists for every uint256 stream. -/
theorem progress (fit : level start < 2^256) (words : ∀ y ∈ ys, y < 2^256) :
    ∃ t, Committed Smoother "observe" start ys t := by
  suffices extend : ∀ tail : List Nat, (∀ y ∈ tail, y < 2^256) →
      ∀ before s, Committed Smoother "observe" start before s →
        ∃ t, Committed Smoother "observe" start (before ++ tail) t by
    exact extend ys words [] start .nil
  intro tail
  induction tail with
  | nil => exact fun _ _ s prior => ⟨s,by simpa using prior⟩
  | cons y tail ih =>
    intro data before s prior
    have input := data y (by simp)
    have run := (observe (static := false) (sender := 1) (by decide)
      (history fit prior).2.1 input).mpr ⟨rfl,rfl⟩
    have more := prior.write input run rfl
    simpa using ih (fun a ha => data a (List.mem_cons_of_mem _ ha)) _ _ more

/-- The signal 3 remains invisible at zero. It attains the exact maximum
    error for every finite history length, including zero. -/
theorem extremal (k : Nat) :
    Committed Smoother "observe" empty (List.replicate k 3) empty ∧
      (reference 0 (List.replicate k 3)).num = 3 * (4^k - 3^k) := by
  induction k with
  | zero => exact ⟨.nil,rfl⟩
  | succ k ih =>
    rw [List.replicate_succ']
    constructor
    · have same : Cell.put empty "level" (step (level empty) 3) = empty := by
        funext key
        simp [Cell.put,empty,step,level]
      have run := (observe (s := empty) (static := false) (sender := 1) (y := 3)
        (by decide) (by decide) (by decide)).mpr ⟨rfl,same.symm⟩
      exact ih.1.write (by decide) run rfl
    · have le := Nat.pow_le_pow_left (by decide : 3 ≤ 4) k
      rw [append,smooth]
      simp only [ih.2,denominator,List.length_replicate,Nat.pow_succ]
      omega

private theorem geometric (k : Nat) : (k+3)*3^k ≤ 3*4^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ,Nat.pow_succ,←Nat.mul_assoc,←Nat.mul_assoc 3]
    simp only [Nat.add_mul] at ih ⊢
    omega

/-- No uniform rational bound smaller than three can hold over all
    history lengths. The witnesses use only the single observation 3. -/
theorem sharpness (a b : Nat) (less : a < 3*b) :
    ∃ ys, Committed Smoother "observe" empty ys empty ∧
      a*(reference 0 ys).den < b*(reference 0 ys).num := by
  let k := 9*b
  obtain ⟨h,eq⟩ := extremal k
  refine ⟨_,h,?_⟩
  rw [denominator,List.length_replicate,eq]
  have pos : 0 < 3^k := Nat.pow_pos (by decide)
  have estimate : (9*b+3)*3^k ≤ 3*4^k := geometric k
  have cmp := Nat.mul_le_mul_right (4^k) (show a+1 ≤ 3*b from less)
  rw [Nat.add_mul,Nat.mul_assoc] at estimate
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at cmp
  rw [Nat.mul_left_comm b,Nat.mul_sub]
  omega

end Smoother
end FormalEVM.DSL.Examples

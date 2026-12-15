import FormalEVM.IR.Auto.KernelReplay

/-! Arithmetic and internal calls in state-changing methods. Reduce the
machine path independently before simplifying the DSL in branch context.
This avoids copying the entire state transition at every opcode. -/
namespace FormalEVM.IR.Auto.FrameProof
open EVM DSL.Fixed

theorem ignorePure {α β : Type} (op : Option α) :
    (DSL.Fixed.Flow.bind (liftM op) (fun _ => .fail) : DSL.Fixed.Flow β) = .fail := by
  cases op <;> rfl

theorem checkedMul (x y : Nat) :
    (monadLift (DSL.Checked.mul x y) : DSL.Fixed.Flow Nat) =
      if x*y < modulus then .done (x*y) else .fail := by
  unfold DSL.Checked.mul
  split <;> rfl

theorem arithmeticAdd (x y : Nat) (xs : List Nat) (bad : Prop) (next : List Nat → Prop) :
    Arithmetic.eval .add x y xs bad next ↔
      x < modulus ∧ y < modulus ∧ xs.length + 24 ≤ 1024 ∧
      (¬ x+y < modulus → bad) ∧ (x+y < modulus → next ((x+y)::xs)) := by
  by_cases h : x+y < modulus <;> simp [Arithmetic.eval,DSL.Checked.Bin.eval,DSL.Checked.add,← show modulus = 2^256 from rfl,h]

theorem arithmeticMul (x y : Nat) (xs : List Nat) (bad : Prop) (next : List Nat → Prop) :
    Arithmetic.eval .mul x y xs bad next ↔
      x < modulus ∧ y < modulus ∧ xs.length + 24 ≤ 1024 ∧
      (¬ y*x < modulus → bad) ∧ (y*x < modulus → next ((y*x)::xs)) := by
  by_cases h : y*x < modulus <;> simp [Arithmetic.eval,DSL.Checked.Bin.eval,DSL.Checked.mul,← show modulus = 2^256 from rfl,Nat.mul_comm x y,h]

theorem arithmeticDiv (x y : Nat) (xs : List Nat) (bad : Prop) (next : List Nat → Prop) :
    Arithmetic.eval .div x y xs bad next ↔
      x < modulus ∧ y < modulus ∧ xs.length + 24 ≤ 1024 ∧
      (y = 0 → bad) ∧ (y ≠ 0 → next ((x/y)::xs)) := by
  by_cases h : y = 0
  · simp [Arithmetic.eval,DSL.Checked.Bin.eval,DSL.Checked.div,h]
  · simp (config := {contextual := true}) [Arithmetic.eval,DSL.Checked.Bin.eval,DSL.Checked.div,h,
      show x < modulus → x / y < modulus from fun hx => Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx]

theorem arithmeticSub (x y : Nat) (xs : List Nat) (bad : Prop) (next : List Nat → Prop) :
    Arithmetic.eval .sub x y xs bad next ↔
      x < modulus ∧ y < modulus ∧ xs.length + 24 ≤ 1024 ∧
      (¬ y ≤ x → bad) ∧ (y ≤ x → next ((x-y)::xs)) := by
  by_cases h : y ≤ x
  · simp (config := {contextual := true}) [Arithmetic.eval,DSL.Checked.Bin.eval,DSL.Checked.sub,h,
      show x < modulus → x - y < modulus from fun hx => Nat.lt_of_le_of_lt (Nat.sub_le _ _) hx]
  · simp [Arithmetic.eval,DSL.Checked.Bin.eval,DSL.Checked.sub,h]

theorem checkedBind {α β : Type} (p : Prop) [Decidable p] (x : Option α) (f : α → Option β) :
    (if p then x else none).bind f = if p then x.bind f else none := by split <;> rfl

theorem refusedBind {α β : Type} (p : Prop) [Decidable p] (x : Option α) (f : α → Option β) :
    (if p then none else x).bind f = if p then none else x.bind f := by split <;> rfl

theorem quotientBound {x y : Nat} (h : x < 2^256) : x/y < 2^256 :=
  Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h

/-- Decimal scale factors reduce without expanding binary ABI bounds. -/
theorem decimalStep (n : Nat) : (10:Nat)^(n+1) = 10^n * 10 := Nat.pow_succ _ _

/-- Keep the unsigned predecessor opaque during symbolic execution of SUB
until GT supplies the upper bound. Expanding its modulus eagerly is costly. -/
def predWord (x : Nat) : Nat := (x+modulus-1) % modulus

theorem subOne (x : Nat) : Checked.Plain.word .sub x 1 = predWord x := rfl

theorem positiveBelow {n x : Nat} (hx : x < 2^256) (bound : n+2 ≤ 2^256) :
    n < predWord x ↔ x = 0 ∨ ¬ x < n+2 := by
  unfold predWord
  change x < modulus at hx
  change n+2 ≤ modulus at bound
  by_cases h : x = 0
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem bindChoice {α β : Type} (p : Prop) [Decidable p] (x y : DSL.Fixed.Flow β)
    (f : β → DSL.Fixed.Flow α) :
    DSL.Fixed.Flow.bind (if p then x else y) f =
      if p then DSL.Fixed.Flow.bind x f else DSL.Fixed.Flow.bind y f :=
  apply_ite (fun v => DSL.Fixed.Flow.bind v f) p x y

macro "replay_calculations" "[" rules:ident,* "]" : tactic => `(tactic|
  (apply addWrite
   · factor_words
     intro j f a s ready
     obtain ⟨fits,bounds⟩ := ready
     apply symbolic
     · simp [action,WidthGuard.accepted,Header.accepts,Header.layout,Field.layout,
          Surface.params,DSL.Fixed.accepts,Atom.accepts,WidthGuard.uint,List.range_succ]
       repeat' first | apply And.intro | exact WidthGuard.uint _
     intro w accepted
     rw [expand fits]
     simp only [$[$rules:ident],*] at bounds
     simp [action,Header.accepts,Header.layout,Field.layout,
        arguments,DSL.Fixed.accepts,Atom.accepts,List.range_succ] at accepted
     as_aux_lemma =>
       simp (config := { maxSteps := 300000 }) [FrameProof.Flow.eval, WP.Op.exec,
          Emit.eval, Emit.evalFrom, EmitOp.eval, recordLog, World.Execution.context,
          ↓subOne, Checked.Plain.word,
          Proof.xor_zero,Proof.flag_zero,Storage.State.touch,stored,logs,storeOverlay,cover,
          overlay,Kernel.eval,arithmeticAdd,arithmeticMul, timeBound, $[$rules:ident],*]
       simp (config := { failIfUnchanged := false }) (disch := omega) only [← Nat.not_lt,
          positiveBelow, or_imp]
       normalize_events [Field.decode,Atom.decode,List.range_succ,
          timeBound,checkedAdd,checkedMul,arithmeticAdd,arithmeticMul,
          guardThenFail,ignorePure,expectation,arguments,accepted,$[$rules:ident],*]
       finish_events
       -- Early input rejection can precede a DSL-local checked expression.
       -- Resolve its pure branches after the shared failure is known.
       all_goals dsimp (config := { instances := true, failIfUnchanged := false }) only [List.head?, Option.getD]
       all_goals simp (config := { failIfUnchanged := false }) only [bindChoice, ite_self, DSL.Fixed.Flow.bind]
       -- A shortcut can feed storage words directly to a continuation.
       -- Unfold the modulus only after normalizing checked expressions.
       all_goals try (simp only [EVM.modulus] at *; omega)
       done
   exact True.intro))

end FormalEVM.IR.Auto.FrameProof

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
       simp (config := { maxSteps := 300000 }) [FrameProof.Flow.eval, WP.Op.exec, Emit.eval,
          Emit.evalFrom, EmitOp.eval, recordLog, World.Execution.context, Checked.Plain.word,
          Proof.xor_zero,Proof.flag_zero,Storage.State.touch,stored,logs,storeOverlay,cover,
          overlay,Kernel.eval,arithmeticAdd,arithmeticMul, timeBound, $[$rules:ident],*]
       normalize_events [Field.decode,Atom.decode,List.range_succ,
          timeBound,checkedAdd,checkedMul,arithmeticAdd,arithmeticMul,
          guardThenFail,ignorePure,expectation,arguments,accepted,$[$rules:ident],*]
       finish_events
   exact True.intro))

end FormalEVM.IR.Auto.FrameProof

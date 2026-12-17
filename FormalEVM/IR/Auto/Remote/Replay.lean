import FormalEVM.IR.Auto.Remote.Split
import FormalEVM.IR.Auto.Remote.Table
import FormalEVM.IR.Auto.Remote.Consequences
import FormalEVM.IR.Auto.Calculations
import FormalEVM.IR.Auto.StackSimp

namespace FormalEVM.IR.Auto.FrameProof.Remote
open EVM DSL.Fixed
set_option maxHeartbeats 3000000

theorem Sparse.put_nil_next (v k : Nat) : Sparse.put [] (k+1) v = 0 :: Sparse.put [] k v := by
  simp [Sparse.put,Sparse.extend,List.replicate_succ]

theorem wordBound (data : Bytes) : EVM.read 32 data < 2^256 := read_lt _ _
theorem addrBound (a : World.Address) : a.val < 2^160 := a.isLt

theorem subGuard {x y : Nat} (hx : x < 2^256) (hy : y < 2^256) :
    x < (x+2^256-y)%2^256 ↔ ¬ y ≤ x := by
  by_cases h : y ≤ x
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem subValue {x y : Nat} (hx : x < 2^256) (h : y ≤ x) :
    (x+2^256-y)%2^256 = x-y := by
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem subBound {x y : Nat} (hx : x < 2^256) : x-y < 2^256 :=
  Nat.lt_of_le_of_lt (Nat.sub_le x y) hx

macro "remote_simp" "[" rules:ident,* "]" : tactic => `(tactic|
  (simp (config := {contextual := true, implicitDefEqProofs := false, maxSteps := 300000}) [Models, program, Agrees,
    -Nat.not_lt, ← Nat.not_lt, Trace.eval, safeOp, WP.Op.exec, ↓dupTop, ↓swapNext, ↓swapThird, EmitOp.eval, WP.words, -Nat.reducePow,
    List.getElem?_cons_zero, List.getElem?_cons_succ, readOK, operands, argsFor, World.Execution.StaticRead.Resume.rest,
    Sparse.get, Nat.mod_eq_of_lt, encoded, asks, payload,
    World.Execution.context, Checked.Plain.word, Proof.xor_zero, Proof.flag_zero,
    Storage.State.touch, stored, logs, storeOverlay, cover,
    Atom.accepts, Atom.decode, Field.layout, Field.decode,
    Endpoint.admit, action, query, Header.accepts, Header.layout, DSL.Fixed.accepts,
    applyArgs, DSL.Fixed.require, Bind.bind, Pure.pure, DSL.Fixed.Flow.bind,
    Surface.params, Surface.message, overlay, modulus, wordBound, addrBound, DSL.Checked.sub,
    subGuard, subValue, subBound, $[$rules:ident],*]))

theorem acceptedAddress (a : World.Address) :
    DSL.Fixed.accepts [.address] [a.val] = true := by simp [DSL.Fixed.accepts, Atom.accepts, a.isLt]

/- Cache one common selector calculation. Other closed ABI headers
    are checked directly by the fallback in `finish_remote`. -/
set_option maxRecDepth 64000 in
theorem tokenBalanceTag : 0x70a08231 =
    EVM.methodID (⟨"balanceOf",[.scalar .address],[.scalar .uint],true⟩ : Header).canonical := by decide +kernel

set_option maxRecDepth 64000 in
theorem tokenSupplyTag : 0x18160ddd =
    EVM.methodID (⟨"totalSupply",[],[.scalar .uint],true⟩ : Header).canonical := by decide +kernel

macro "finish_remote" : tactic => `(tactic|
  (repeat' first | apply And.intro | intro
   all_goals first | omega | (exact acceptedAddress _) | (exact tokenBalanceTag) | (exact tokenSupplyTag) | rfl | decide +kernel))

theorem splitIndex {P : Nat → Prop} {n : Nat}
    (last : P n) (others : ∀ k, k < n → P k) : ∀ k, k < n+1 → P k := by
  intro k h
  by_cases eq : k = n
  · exact eq.symm ▸ last
  · exact others k (by omega)

theorem emptyIndex {P : Nat → Prop} : ∀ k, k < 0 → P k := by omega

def fromWords (h : Header) (data : Nat → Nat) :=
  (List.range h.layout.length).map fun n => data (4+32*n)

def transition {σ : Type} (d : Endpoint σ) (a : σ) (j : World.Execution.State) (f : World.Frame) (data : Nat → Nat) :=
  d.body a (Surface.message j f) (fromWords d.header data)

theorem viaWords {j : World.Execution.State} {f : World.Frame} {σ : Type} {a : σ}
    {d : Endpoint σ} {Q : Postcondition σ} {held : Bool} {t : Trace} {s : Storage.State}
    (valid : d.header.accepts (Surface.params d.header (World.Pure.input f)) = true)
    (proof : ∀ data : Nat → Nat, (∀ n, data n < 2^256) →
      t.eval data (World.Pure.input f) (World.Execution.context j f)
        j.ledger.state.timestamp.val held Q [] s []
        (transition d a j f data)) :
    Models j f held Q t [] s [] (program d a j f) := by
  unfold program DSL.Fixed.Endpoint.admit
  simp only [valid, ite_true]
  exact proof (WP.words (World.Pure.input f)) (fun _ => wordBound _)

/-- Check a discriminant before the rest of a trace. Calldata and the
    admissibility test use the same arbitrary word, even on failing paths. -/
def admitted {σ : Type} (d : Endpoint σ) (a : σ) (j : World.Execution.State) (f : World.Frame) (data : Nat → Nat) :=
  d.admit a (Surface.message j f) (fromWords d.header data)

/-- Retain the full ABI decision for endpoints accepting narrow input words. -/
theorem viaAdmitted {j : World.Execution.State} {f : World.Frame} {σ : Type} {a : σ}
    {d : Endpoint σ} {Q : Postcondition σ} {held : Bool} {t : Trace} {s : Storage.State}
    (proof : ∀ data : Nat → Nat, (∀ n, data n < 2^256) →
      t.eval data (World.Pure.input f) (World.Execution.context j f)
        j.ledger.state.timestamp.val held Q [] s []
        (admitted d a j f data)) :
    Models j f held Q t [] s [] (program d a j f) :=
  proof (WP.words (World.Pure.input f)) (fun _ => wordBound _)

theorem cleanWord {x n : Nat} : x >>> n = 0 ↔ x < 2^n := by
  rw [Nat.shiftRight_eq_div_pow]
  refine ⟨fun h => Decidable.byContradiction fun ge => ?_, Nat.div_eq_of_lt⟩
  exact Nat.ne_of_gt (Nat.div_pos (Nat.le_of_not_gt ge) (Nat.pow_pos (by omega))) h

def replaceWord (data : Nat → Nat) (atByte val k : Nat) :=
  if k = atByte then val else data k

theorem viaWord {j : World.Execution.State} {f : World.Frame} {σ : Type} {a : σ}
    {d : Endpoint σ} {Q : Postcondition σ} {held : Bool} {t : Trace} {s : Storage.State}
    (atByte : Nat)
    (proof : ∀ data : Nat → Nat, (∀ n, data n < 2^256) → ∀ v, v < 2^256 →
      t.eval (replaceWord data atByte v) (World.Pure.input f) (World.Execution.context j f)
        j.ledger.state.timestamp.val held Q [] s []
        (admitted d a j f (replaceWord data atByte v))) :
    Models j f held Q t [] s [] (program d a j f) := by
  let data := WP.words (World.Pure.input f)
  have same : replaceWord data atByte (data atByte) = data := by
    funext k
    by_cases h : k = atByte <;> simp [replaceWord,h]
  have h := proof data (fun _ => wordBound _) (data atByte) (wordBound _)
  rw [same] at h
  exact h

theorem booleanCases {P : Nat → Prop} (bad : ∀ n, ¬ n < 2 → n < 2^256 → P n)
    (no : P 0) (yes : P 1) : ∀ n, n < 2^256 → P n := by
  intro n hn
  by_cases h : n < 2
  · rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> assumption
  exact bad n h hn

/-- Split the raw ABI word before decoding it. This also covers noncanonical
encodings and negative signed indices outside the allowed array range. -/
theorem indexCases (limit : Nat) {P : Nat → Prop}
    (bad : ∀ n, ¬ n < limit → n < 2^256 → P n)
    (ok : ∀ n, n < limit → P n) : ∀ n, n < 2^256 → P n := by
  by_cases b : limit = 2
  · subst limit
    exact booleanCases bad (ok 0 (by decide)) (ok 1 (by decide))
  exact fun n hn => if h : n < limit then ok n h else bad n h hn

theorem deniedIndex {n limit : Nat} (bad : ¬ n < limit)
    (fits : n < 2^256) :
    DSL.Fixed.index (signed n) limit = none := by
  unfold DSL.Fixed.index signed
  split <;> split <;> first | rfl | omega

theorem guardDomain {P Q : Nat → Prop} {k : Nat}
    (valid : ∀ i, i<k → P i) (invalid : ∀ i, k ≤ i → Q i) :
    ∀ i, (i<k → P i) ∧ (k ≤ i → Q i) := fun i => ⟨valid i, invalid i⟩

/-- Decode the DSL and reduce the machine independently. This avoids
    re-expanding the program beneath every opcode and call continuation. -/
macro "one_remote" "[" rules:ident,* "]" "model" "[" semRules:ident,* "]" : tactic => `(tactic|
  (refine ⟨rfl,?_⟩
   intro j f a s ready
   obtain ⟨fits,bounds⟩ := ready
   rw [expand fits]
   try simp only [$[$rules:ident],*] at bounds
   apply viaWords
   · simp [action, query, Header.accepts, Header.layout, DSL.Fixed.accepts, Atom.accepts,
        Field.layout, Surface.params, List.range_succ, -Nat.reducePow, wordBound]
   intro data bound
   generalize hp : transition _ _ _ _ _ = prog
   simp (config := {implicitDefEqProofs := false, maxSteps := 300000}) [↓askStep, Trace.eval, safeOp, WP.Op.exec, ↓dupTop, ↓swapNext, ↓swapThird, EmitOp.eval, -Nat.reducePow,
      List.getElem?_cons_zero, List.getElem?_cons_succ,
      World.Execution.context, Checked.Plain.word, Proof.xor_zero, Proof.flag_zero,
      Storage.State.touch, stored, logs, storeOverlay, cover, overlay, modulus, action, query,
      $[$rules:ident],*]
   simp (config := {implicitDefEqProofs := false, maxSteps := 300000}) [transition, fromWords, action, query, Header.layout, Atom.decode, Field.layout, Field.decode, Surface.message,
       applyArgs, List.range_succ, DSL.Fixed.require, Bind.bind, Pure.pure, DSL.Fixed.Flow.bind, -Nat.reducePow,
       $[$rules:ident],*] at hp
   subst prog

   try
     generalize idxEq : data 4 = idx
     clear idxEq
     revert idx
     refine guardDomain ?_ ?_
     case refine_2 =>
       intro i h
       simp [show ¬i < _ from Nat.not_lt.mpr h, DSL.Fixed.Flow.bind]
     repeat' first | refine emptyIndex | refine splitIndex ?_ ?_
   all_goals remote_simp [bound,bounds,$[$rules:ident],*, $[$semRules:ident],*]
   all_goals finish_remote))

/-- Replay ABI admission and address checks under the same symbolic calldata.
Only the path where all words fit may reach an external request. -/
macro "one_remote_input" "[" rules:ident,* "]" : tactic => `(tactic|
  (refine ⟨rfl,?_⟩
   intro j f a s ready
   obtain ⟨fits,bounds⟩ := ready
   rw [expand fits]
   try simp only [$[$rules:ident],*] at bounds
   apply viaAdmitted
   intro data bound
   remote_simp [admitted, fromWords, List.range_succ, cleanWord, ne_eq, bound, bounds, $[$rules:ident],*]
   all_goals finish_remote))

macro "replay_remote_inputs" "[" rules:ident,* "]" : tactic => `(tactic|
  (repeat' apply addWrite
   all_goals first | exact True.intro | one_remote_input [$[$rules:ident],*]))

/-- Prove the semantics of all lifted query and action rows. -/
macro "replay_remote" "[" rules:ident,* "]" : tactic => `(tactic|
  (repeat' apply addWrite
   all_goals first | exact True.intro | one_remote [$[$rules:ident],*] model []))

/-- Keep the optional arithmetic in the DSL folded until each machine
    guard is in scope. Failure propagates through independent pure binds,
    even when the compiler evaluates operands in a different order. -/
macro "replay_remote_math" "[" rules:ident,* "]" "model" "[" semRules:ident,* "]" : tactic => `(tactic|
  (repeat' apply addWrite
   all_goals first | exact True.intro |
     one_remote [Kernel.eval, arithmeticMul, arithmeticDiv, arithmeticAdd, arithmeticSub,
       timeBound,modulus,Checked.words_cons,Checked.words_nil,$[$rules:ident],*]
       model [DSL.Checked.mul,DSL.Checked.div,DSL.Checked.add,Option.bind_eq_bind,
         checkedBind,refusedBind,quotientBound,decimalStep,$[$semRules:ident],*]))

/-- The low product divided by a nonzero factor recovers the other
    operand precisely on a successful checked multiplication. Both orders
    can occur after normalizing products in the contextual replay pass. -/
theorem scaleFits {k x : Nat} (nz : k ≠ 0) :
    k*x % 2^256 / k = x ↔ k*x < 2^256 := by
  constructor
  · intro hx
    have h := Nat.div_mul_le_self (k*x % 2^256) k
    rw [hx, Nat.mul_comm x] at h
    exact Nat.lt_of_le_of_lt h (Nat.mod_lt _ (by decide))
  · intro fit
    rw [Nat.mod_eq_of_lt fit, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero nz)]

theorem scaleFitsSwap {k x : Nat} (nz : k ≠ 0) :
    x*k % 2^256 / k = x ↔ x*k < 2^256 := by
  rw [Nat.mul_comm x, scaleFits nz]

/-- Both replay interpreters use the same stack implementation of scaling.
    Pass the interpreter equation explicitly so the simplifier only unfolds
    the current trace type. -/
macro "prove_scale_block" step:ident xs:ident x:ident k:ident width:ident pos:ident : tactic => `(tactic|
  (by_cases ok : ($xs:ident).length + 4 ≤ 1024
   · have h3 : ($xs:ident).length + 3 ≤ 1024 := by omega
     have h0 : ($xs:ident).length ≤ 1021 := by omega
     have l1 : ($xs:ident).length + 1 < 1024 := by omega
     have h1 : ($xs:ident).length + 1 ≤ 1024 := by omega
     have l2 : ($xs:ident).length + 2 < 1024 := by omega
     have l3 : ($xs:ident).length + 3 < 1024 := by omega
     have check : $k:ident * $x:ident % modulus / $k:ident = $x:ident ↔ $k:ident * $x:ident < modulus :=
       scaleFits (Nat.ne_of_gt $pos:ident)
     by_cases fits : $k:ident * $x:ident < modulus <;>
       simp [$step:ident,safeOp,EmitOp.eval,WP.Op.exec,Checked.Plain.word,
         $width:ident,ok,h0,h1,h3,l1,l2,l3,Nat.mul_comm $x:ident $k:ident,
         Proof.xor_zero, check, fits]
     rw [Nat.mod_eq_of_lt fits]
   · have l3 : ¬ ($xs:ident).length + 3 < 1024 := by omega
     simp [$step:ident,safeOp,EmitOp.eval,ok,l3]))

/-- For a nonzero factor the quotient of the low word by that factor
recovers the other operand exactly when multiplication fits. Check the
shortened branch against the same DSL edge as a generic checked MUL. -/
theorem readScale
    {σ : Type} {data : Nat → Nat} {i : EVM.Input} {e : Storage.Env}
    {clock : Nat} {held : Bool} {Q : Postcondition σ} {tail : Trace}
    {ws xs : List Nat} {t : Storage.State} {prog : DSL.Fixed.Flow (Result σ)}
    {x k d w : Nat} (width : 1 ≤ w ∧ w ≤ 32) (pos : 0 < k) :
    Trace.eval data i e clock held Q
      (.op (.dup 2) (.op (.dup 2) (.mul (.op (.swap 2) (.op (.dup 3)
      (.op (.next (.binary .div)) (.op .xor (.op (.next (.push w d)) (.branch d tail .revert)))))))))
      (x::k::xs) t ws prog =
    (xs.length + 4 ≤ 1024 ∧ (¬ x*k < modulus → prog = .fail) ∧
      (x*k < modulus → tail.eval data i e clock held Q ((x*k)::xs) t ws prog)) := by
  prove_scale_block Trace.eval xs x k width pos

/-- A sum stays opaque to the simplifier unless a known nonzero operand
    discharges its zero test. Expanding every sum to a conjunction would
    destroy the branch hypothesis for a checked DIV with unknown operands. -/
theorem nonzeroLeft {x y : Nat} (h : x ≠ 0) : x + y ≠ 0 :=
  fun z => h (Nat.add_eq_zero_iff.mp z).1

theorem nonzeroRight {x y : Nat} (h : y ≠ 0) : x + y ≠ 0 :=
  fun z => h (Nat.add_eq_zero_iff.mp z).2

theorem guardedSubtract {x y : Nat} (hx : x < 2^256) (h : y < x) :
    (x+2^256-y)%2^256 = x-y := subValue hx (Nat.le_of_lt h)

theorem reverseStrict {x y : Nat} (h : y < x) : ¬ x < y :=
  Nat.not_lt_of_ge (Nat.le_of_lt h)

theorem positiveDifference {x y : Nat} (h : y < x) : x-y ≠ 0 :=
  Nat.ne_of_gt (Nat.sub_pos_of_lt h)

/-- The scaled denominator is zero or at least two. The EVM quotient
    has room for an increment in both cases. The preceding checked
    division still has to reject zero separately. -/
theorem scaledQuotientSucc {x d k : Nat} (hx : x < 2^256) (hk : 2 ≤ k) :
    x/(d*k) + 1 < 2^256 := by
  by_cases hd : d = 0
  · subst d
    simp
  have bound : 2 ≤ d*k := Nat.le_trans hk (by simpa using Nat.mul_le_mul_right k (Nat.pos_of_ne_zero hd))
  have h := Nat.div_le_div_left (a := x) bound (by decide)
  omega

theorem scaledQuotientWord {x d k : Nat} (hx : x < 2^256) (hk : 2 ≤ k) :
    (x/(d*k) + 1) % 2^256 = x/(d*k) + 1 :=
  Nat.mod_eq_of_lt (scaledQuotientSucc hx hk)

/-- `Nat.add_comm` may normalize a checked increment with the literal first.
    Keep the bound and the raw EVM word rule available in either order. -/
theorem scaledQuotientSuccLeft {x d k : Nat} (hx : x < 2^256) (hk : 2 ≤ k) :
    1 + x/(d*k) < 2^256 := by
  rw [Nat.add_comm 1]
  exact scaledQuotientSucc hx hk

theorem scaledQuotientWordLeft {x d k : Nat} (hx : x < 2^256) (hk : 2 ≤ k) :
    (1 + x/(d*k)) % 2^256 = 1 + x/(d*k) :=
  Nat.mod_eq_of_lt (scaledQuotientSuccLeft hx hk)

/-- Replay a strict read with guarded arithmetic. First discharge the path
    conditions, then project the output record under the resulting bounds. -/
macro "replay_checked_reads" "[" rules:ident,* "]" : tactic => `(tactic|
  (repeat' apply addWrite
   all_goals first | exact True.intro |
     (refine ⟨rfl,?_⟩
      intro j f a s ready
      obtain ⟨fits,bounds⟩ := ready
      rw [expand fits]
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, modulus,
        $[$rules:ident],*] at bounds
      apply viaAdmitted
      intro data bound
      remote_simp [admitted, fromWords, List.range_succ, cleanWord, ne_eq, bound, bounds,
        Nat.pos_iff_ne_zero, timeBound, guardedSubtract, positiveDifference, reverseStrict,
        nonzeroLeft, nonzeroRight, Nat.mul_ne_zero, Nat.add_comm,
        arithmeticMul, arithmeticAdd, arithmeticDiv, arithmeticSub,
        DSL.Checked.add, DSL.Checked.mul, DSL.Checked.div, quotientBound,
        scaledQuotientSucc, scaledQuotientWord, scaledQuotientSuccLeft, scaledQuotientWordLeft,
        Option.bind_eq_bind, checkedBind, refusedBind, $[$rules:ident],*]
      repeat' first | apply And.intro | intro
      all_goals try simp [*, $[$rules:ident],*, DSL.Fixed.accepts, Atom.accepts,
        Field.layout, cover, -Nat.reducePow, quotientBound, scaledQuotientSucc, scaledQuotientSuccLeft]
      all_goals finish_remote)))

end FormalEVM.IR.Auto.FrameProof.Remote

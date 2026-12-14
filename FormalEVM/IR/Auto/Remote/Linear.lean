import FormalEVM.IR.Auto.Remote.Domain
import FormalEVM.IR.Auto.Remote.Delayed

/-! Normalize checked DSL programs without substituting arithmetic expressions
for intermediate words. Every partial operation leaves exactly one bind.
This makes it possible to replay a graph one operation at a time. -/
namespace FormalEVM.IR.Auto.FrameProof.Remote
open DSL.Fixed EVM

theorem liftOptionBind {α β : Type} (x : Option α) (f : α → Option β) :
    (liftM (x.bind f) : DSL.Fixed.Flow β) = DSL.Fixed.Flow.bind (liftM x) (fun y => liftM (f y)) := by
  cases x <;> rfl

theorem flowAssoc {α β γ : Type} (x : DSL.Fixed.Flow α) (f : α → DSL.Fixed.Flow β) (g : β → DSL.Fixed.Flow γ) :
    DSL.Fixed.Flow.bind (DSL.Fixed.Flow.bind x f) g = DSL.Fixed.Flow.bind x (fun y => DSL.Fixed.Flow.bind (f y) g) := by
  induction x with
  | call req resume ih => simp only [DSL.Fixed.Flow.bind, ih]
  | _ => rfl

theorem guardTrue : (guard True : Option Unit) = some () := rfl

theorem nonzeroDivision (x : Nat) {y : Nat} (h : y ≠ 0) :
    DSL.Checked.div x y = some (x/y) := by simp [DSL.Checked.div,h]

def verifyBin (x y room : Nat) (p : Option Nat) (bad : Prop) (k : Nat → Prop) :=
  x < modulus ∧ y < modulus ∧ room + 24 ≤ 1024 ∧
    (p = none → bad) ∧ ∀ z, p = some z → z < modulus → k z

theorem arithmeticStep (op : DSL.Checked.Bin) (x y : Nat) (xs : List Nat)
    (bad : Prop) (k : List Nat → Prop) :
    Arithmetic.eval op x y xs bad k ↔
    verifyBin x y xs.length (op.eval x y) bad (fun z => k (z::xs)) := Iff.rfl

/-- Reduce the successor first, so shared tails are replayed only once
    when the guard is determined by a specialized argument. -/
theorem branchStep {σ : Type} {data : Nat → Nat} {i : EVM.Input} {e : Storage.Env}
    {time : Nat} {held : Bool} {Q : Postcondition σ} {no yes : Trace} {d k x : Nat}
    {ws xs : List Nat} {t : Storage.State} {prog : DSL.Fixed.Flow (Result σ)} :
    Trace.eval data i e time held Q (.branch d no yes) (k::x::xs) t ws prog =
      if k = d ∧ xs.length ≤ 1024 then
        Trace.eval data i e time held Q (if x = 0 then no else yes) xs t ws prog
      else False := by
  by_cases h : x = 0 <;> simp [Trace.eval,h]

/- For concrete memory indices, recursive expansion avoids computing the
   length of successive sparse overlays under a conditional rewrite. -/
theorem extend_nil_zero : Sparse.extend [] 0 = [0] := rfl
theorem extend_nil_next (k : Nat) : Sparse.extend [] (k+1) = 0::Sparse.extend [] k := by
  simp [Sparse.extend,List.replicate_succ]
theorem extend_cons_zero (w : Nat) (ws : List Nat) : Sparse.extend (w::ws) 0 = w::ws := by
  simp [Sparse.extend]
theorem extend_cons_next (w k : Nat) (ws : List Nat) :
    Sparse.extend (w::ws) (k+1) = w::Sparse.extend ws k := by
  simp [Sparse.extend]

/-- A checked machine step. The program parameter stays outside the continuation
until its head operation has been matched. This keeps the two tails opaque. -/
def edge {α} (prior : Prop) (res : Option Nat) (k : Nat → DSL.Fixed.Flow α → Prop) (p : DSL.Fixed.Flow α) :=
  prior ∧ (res = none → p = .fail) ∧ ∀ z, res = some z → z < modulus → k z p

/-- Eliminate both failure branches and continue with a fresh bounded word. -/
theorem paired {α} {x y : Option Nat} {prior : Prop} {prog : Nat → DSL.Fixed.Flow α} {k : Nat → DSL.Fixed.Flow α → Prop}
    (ready : prior) (same : x = y) (success : ∀ z, z < modulus → k z (prog z)) :
    edge prior x k (DSL.Fixed.Flow.bind (liftM y) prog) := by
  subst y
  refine ⟨ready, ?_, ?_⟩
  · intro h
    rw [h]
    rfl
  intro z h hz
  rw [h]
  exact success z hz

section
variable {σ : Type} {data : Nat → Nat} {i : EVM.Input} {e : Storage.Env}
    {clock : Nat} {held : Bool} {Q : Postcondition σ} {tail : Trace}
    {ws xs : List Nat} {t : Storage.State} {prog : DSL.Fixed.Flow (Result σ)}

theorem binEdge {op : DSL.Checked.Bin} {d x y : Nat} :
    Trace.eval data i e clock held Q (.calc op d tail) (x::y::xs) t ws prog =
    edge (x < modulus ∧ y < modulus ∧ xs.length + 24 ≤ 1024) (op.eval x y)
      (fun z p => tail.eval data i e clock held Q (z::xs) t ws p) prog := by
  simp only [Trace.eval,edge,Arithmetic.eval,and_assoc]

theorem kernelEdge {k : Kernel} {ret : Nat} :
    Trace.eval data i e clock held Q (.kernel k ret tail) xs t ws prog =
    let args := xs.take k.arity
    let rest := xs.drop (k.arity + 1)
    edge (xs = args ++ ret::rest ∧ args.length = k.arity ∧ Checked.Words args ∧ k.accepts args ∧
      rest.length + k.reserve ≤ 1024) (k.apply args)
      (fun z p => tail.eval data i e clock held Q (z::rest) t ws p) prog := by
  simp only [Trace.eval,edge,Kernel.eval,and_assoc]

end

/-- Match one external read as a unit, retaining the stale scratch suffix.
    Failures and malformed replies must have the same rollback in the DSL. -/
theorem matchingCall {σ : Type} {ret : Nat} {xs ws : List Nat} {req : Request}
    {resume : Reply → DSL.Fixed.Flow (Result σ)}
    {k : Nat → (Nat → Bool) → DSL.Fixed.Flow (Result σ) → Prop}
    (ready : readOK req ∧ xs = operands req ret (xs.drop 6) ∧
      ws = encoded req ++ ws.drop (req.args.length+1) ∧ (xs.drop 6).length ≤ 1017 ∧
      resume .reverted = .fail ∧ resume .malformed = .fail)
    (success : ∀ n, n < 2^256 → ∀ warm, k n warm (resume (.returned [n]))) :
    asks ret xs ws k (.call req resume) := by
  simp only [asks]
  exact ⟨ready.1,ready.2.1,ready.2.2.1,ready.2.2.2.1,ready.2.2.2.2.1,ready.2.2.2.2.2,success⟩

theorem mulComm (x y : Nat) : DSL.Checked.mul x y = DSL.Checked.mul y x := by
  unfold DSL.Checked.mul
  rw [Nat.mul_comm]

-- Unfold the ABI and the program before distributing bind over calls.
-- Keeping the two rewrites separate bounds kernel conversion on large scales.
theorem scalePow (x m n : Nat) :
    DSL.Checked.mul x (m^n) = DSL.Checked.mul (m^n) x := mulComm _ _

macro "linearize_remote" p:ident "[" rules:ident,* "]" : tactic => `(tactic|
  (simp (config := {implicitDefEqProofs := false, maxSteps := 120000}) [admitted,
    fromWords, action, query, Header.layout, Atom.decode, Field.layout, Field.decode, Surface.message,
    applyArgs, List.range_succ, DSL.Fixed.require, Bind.bind, Pure.pure, -Nat.reducePow,
    Endpoint.admit, Header.accepts, DSL.Fixed.accepts, Atom.accepts, index, signed,
    replaceWord, guardTrue, nonzeroDivision, $[$rules:ident],*] at $p:ident))

macro "sequence_binds" p:ident : tactic => `(tactic|
  (simp (config := {implicitDefEqProofs := false})
    [liftOptionBind, flowAssoc, DSL.Fixed.Flow.bind, -Nat.reducePow] at $p:ident))

theorem scaleProduct (x a b c d : Nat) :
    DSL.Checked.mul x (a^b * c^d) = DSL.Checked.mul (a^b * c^d) x := mulComm _ _

/-- Check the proof of each remaining subgoal separately so that kernel conversion
does not reopen every preceding arithmetic operation at every step. -/
macro "replay_stages" "[" ts:tactic,* "]" : tactic => do
  let last::rest := ts.getElems.toList.reverse | Lean.Macro.throwError "empty replay"
  let mut out := last
  for t in rest do
    out ← `(tactic| ($t:tactic; as_aux_lemma => $out:tactic))
  return out

/-- Expose external calls first, while the arithmetic function remains opaque.
Keep large fixed scales on the left of a product before normalizing nested binds.
The continuation consumes the very same program equation and machine goal. -/
macro "replay_checked" p:ident prog:ident "using" block:ident
    "model" "[" semRules:ident,* "]" "arith_rules" "[" mathRules:ident,* "]"
    "finish_with" tail:tactic : tactic => `(tactic|
  replay_stages [
    linearize_remote $p [$[$semRules:ident],*],
    generalize eqx : $block:ident = opaqueCall at $p:ident,
    sequence_binds $p,
    subst opaqueCall,
    simp (config := {implicitDefEqProofs := false})
      [Bind.bind,Pure.pure,nonzeroDivision,-Nat.reducePow,guardTrue,$[$mathRules:ident],*] at $p:ident,
    (try simp only [scalePow,scaleProduct] at $p:ident),
    sequence_binds $p,
    subst $prog:ident,
    $tail:tactic])

end FormalEVM.IR.Auto.FrameProof.Remote

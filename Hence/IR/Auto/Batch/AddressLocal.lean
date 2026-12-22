import Hence.IR.Auto.Batch.AddressReplay
import Hence.IR.Auto.HeaderUpdates
import Hence.DSL.Fixed.Transfer

namespace Hence.IR.Auto.Batch.AddressTail
open FrameProof Lean Elab Tactic

theorem keyOf (k a : Nat) (h : k ≤ 0xffffffffffffffffffffffff0000000000000000000000000000000000000000)
    (w : a < 2^160) : (k + a) % 2^256 = k + a := by
  apply Nat.mod_eq_of_lt
  omega

theorem overwrite (f : Nat → Nat) (x a b : Nat) : assign (assign f x a) x b = assign f x b := by
  funext y
  by_cases e : y = x <;> simp [assign,e]

theorem observe (f : Nat → Nat) (x y v : Nat) :
    assign f x v y = if y = x then v else f y := rfl

/-- Split the word bound at a conditional read. Each branch can then use
    the same admitted-address or checked-arithmetic bound as a plain read. -/
theorem splitLimit (p : Prop) [Decidable p] (a b n : Nat) :
    (if p then a else b) < n ↔ (p → a < n) ∧ (¬p → b < n) := by by_cases h : p <;> simp [h]

/-- A skipped transfer cannot rely on modular arithmetic. The checked
    credit still needs a word bound, even when the amount is zero. -/
theorem noDebit (n : Nat) : DSL.Checked.sub n 0 = some n := by simp [DSL.Checked.sub]
theorem noCredit (n : Nat) (h : n < 2^256) : DSL.Checked.add n 0 = some n := by
  simp [DSL.Checked.add, h]
theorem sameCell (f : Nat → Nat) (k x : Nat) :
    (if x = k then f k else f x) = f x := by split <;> simp_all
theorem sameStore (f : Nat → Nat) (k n : Nat) (h : f k = n) : assign f k n = f := by
  subst n
  funext x
  exact sameCell f k x
theorem freeDebit (n : Nat) : DSL.Fixed.finiteDebit n 0 = 0 := by simp [DSL.Fixed.finiteDebit]

macro "normalize_noop" : tactic => `(tactic|
  (simp only [noDebit, freeDebit]
   try simp_all only [Nat.reducePow]
   simp (disch := first | assumption | omega | grind only) only
     [Nat.reducePow, noDebit, noCredit, sameCell, sameStore, freeDebit, DSL.Fixed.Normalize.liftSome,
      DSL.Fixed.Flow.bind, ↓reduceIte, and_self, true_and, and_true]))

/-- A comparison before SUB yields a raw modular result on the fallthrough
    edge. Align the checked expression with it only when both the edge and
    the source word bound are present. -/
theorem rawDebit {x y : Nat} (ok : ¬x < y) (h : x < 2^256) :
    DSL.Checked.sub x y = some ((x + 2^256 - y) % 2^256) := by
  have le := Nat.le_of_not_lt ok
  rw [DSL.Checked.sub, ite_eq_left le, Nat.add_comm, Nat.add_sub_assoc le, Nat.add_mod_left,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) h)]

theorem refuseDebit {x y : Nat} (bad : x < y) : DSL.Checked.sub x y = none :=
  ite_eq_right (Nat.not_le_of_lt bad)

macro "normalize_debit" : tactic => `(tactic|
  (simp (disch := assumption) only
    [rawDebit, refuseDebit, DSL.Fixed.Normalize.liftNone,
     DSL.Fixed.Normalize.liftSome, DSL.Fixed.Flow.bind, true_and, and_true]))

/-- A checked credit can duplicate the amount already on the stack instead of
    saving the original balance. Both operands must still fit in a word. -/
theorem rawCredit {x n : Nat} (ok : ¬(n+x)%EVM.modulus < n) (hx : x < EVM.modulus) (hn : n < 2^256) :
    DSL.Checked.add x n = some ((n+x)%EVM.modulus) := by
  have fit := Decidable.byContradiction (mt (FrameProof.carry hn hx).mpr ok)
  rw [FrameProof.unwrapped (x:=n) fit, DSL.Checked.add, ite_eq_left fit]

theorem refuseCredit {x n : Nat} (bad : (n+x)%EVM.modulus < n) (hx : x < EVM.modulus) (hn : n < 2^256) :
    DSL.Checked.add x n = none := ite_eq_right ((FrameProof.carry hn hx).mp bad)

/-- Direct calls may need bounds projected from the admitted arguments.
    Pair replay supplies them as hypotheses. Avoid searching for bounds
    among its (potentially very large) key and log expressions.

    A skipped credit has no carry test. Apply the bounded zero rule before
    rawCredit can turn it into a modular write to an unchanged cell. -/
macro "normalize_credit " bounds:tactic : tactic => `(tactic|
  (simp (disch := first | assumption | exact Nat.mod_lt _ (by decide) |
    (apply (splitLimit _ _ _ _).mpr; constructor <;> intro <;> first | assumption | exact Nat.mod_lt _ (by decide)) |
    $bounds:tactic) only
    [↓noCredit, rawCredit, refuseCredit, DSL.Fixed.Normalize.liftNone,
     DSL.Fixed.Normalize.liftSome, DSL.Fixed.Flow.bind, true_and, and_true]))

/-- Resolve the credit against the result of the debit. The coincidence
    split belongs to symbolic replay and emits no comparison at runtime.
    The ordinary scalar proof remains the first choice for other methods. -/
elab "replay_address_updates " store:ident " with " events:ident " using " "[" extra:ident,* "]" : tactic =>
    withMainContext do
  let es ← elabTerm events none
  let rules := #[store, events] ++ (← Update.eventRules es) ++ extra.getElems
  let typed := (← instantiateMVars (← getMainTarget)).find? (·.isAppOfArity ``Eventful.WithReply 3)
  let (reduce, expected) := if typed.isSome then
    (mkIdent ``Update.symbolicReply, mkIdent ``Update.replyExpectation)
    else (mkIdent ``symbolic, mkIdent ``expectation)
  evalTactic (← `(tactic|
    replay_ready_with [$[$rules:ident],*, limits, store, index, indexR, keyOf, observe,
        DSL.Fixed.transferUnits, DSL.Fixed.Normalize.liftBind, DSL.Fixed.Normalize.bindAssoc,
        DSL.Fixed.ackAction, WidthGuard.acknowledges, Update.replyResult]
      ($reduce:ident, $expected:ident)
      finish w f =>
        first
        | (finish_events; done)
        | repeat' first | apply And.intro | intro
          all_goals by_cases same : w 4 = f.sender.val
          all_goals try normalize_debit
          all_goals try simp_all only [↓reduceIte, DSL.Fixed.Normalize.liftNone, DSL.Fixed.Normalize.liftSome,
            DSL.Fixed.Flow.bind, Eventful.succeeded, Update.replyResult, $[$rules:ident],*]
          -- Resolve the alias and consume any existing Checked.add
          -- equation before trying to reconstruct a raw carry edge.
          all_goals try normalize_credit (grind only)
          all_goals try normalize_noop
          all_goals try normalize_events [overwrite, assign, $[$rules:ident],*]
          all_goals try split <;> omega
          all_goals try grind only
          all_goals try finish_events))

end Hence.IR.Auto.Batch.AddressTail

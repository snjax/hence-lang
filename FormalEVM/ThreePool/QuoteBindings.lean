import FormalEVM.ThreePool.KernelBindings
import FormalEVM.ThreePool.Math.Chain
import FormalEVM.IR.Auto.ViewReplay

namespace FormalEVM.ThreePool
open EVM IR IR.Auto IR.Auto.FrameProof DSL.ThreePool DSL.ThreePool.Math Math.Quote
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

def quoteWords (a : Pool) := ampWords a ∧ a.balances.Fits ∧ a.fee < modulus
def quoteRows := [4,5]
def quoteSlots := [6,13,12,11,10,5,4,3]

theorem quoteNames : (pick methods quoteRows).map (·.header.name) =
    ["get_dy","get_dy_underlying"] := by decide +kernel

def quotes (c : Bytes) (p : Bucket.Plan) : Prop :=
  (pick methods quoteRows).length = quoteRows.length ∧
    ∀ d ∈ pick methods quoteRows, Query.Linked c p (Eventful.Ready quoteWords storage) quoteSlots d

theorem quotesOf {c : Bytes} {p : Bucket.Plan} {rows : List FixedEntry.Row} {labels : List Nat}
    (ts : List Query.Trace)
    (entries : FixedEntry.Checked c p abi.methods rows)
    (destinations : jumpdests c = labels)
    (paths : verifyWith Query.check c p labels (pick methods quoteRows) (pick tags quoteRows) ts = true)
    (lifted : obligations (Query.Implements (Eventful.Ready quoteWords storage) quoteSlots)
      (pick methods quoteRows) ts) : quotes c p :=
  certifyWith Query.check (P := Query.Implements (Eventful.Ready quoteWords storage) quoteSlots)
    entries destinations allTags (by decide +kernel) paths lifted
    (fun h m s id ok imp => Query.link h m s id ok imp)

open DSL.Fixed

theorem badPair (b : Triple) (a fee i j dx : Nat) (u : Bool) (h : ¬ valid i j) :
    getDy b a fee i j dx u = none := by
  unfold Math.Quote.valid at h
  unfold getDy
  cases norm b <;> simp [gross,guard,h,show (failure : Option Unit) = none from rfl]

theorem huge (b : Triple) (a fee i j dx : Nat) (h : dx >>> 197 ≠ 0) :
    getDy b a fee i j dx false = none := by
  by_cases pair : valid i j
  · rw [price,factored pair]
    have lim : 2^197 ≤ dx := by
      rw [Nat.shiftRight_eq_div_pow] at h
      exact Nat.le_of_not_lt (fun lt => h (Nat.div_eq_of_lt lt))
    have bad : ¬ dx * rate i < 2^256 := by rw [rawRate]; split <;> omega
    simp [delta,mulDiv,DSL.Checked.mul,bad]
  exact badPair _ _ _ _ _ _ _ pair

theorem wireIndex {x : Nat} (bound : x < 2^256) :
    index (signed x) 3 = if x < 3 then some x else none := by
  unfold index signed
  split <;> split <;> split
  all_goals first | rfl | omega | simp <;> omega

theorem wireQuote (s : Pool) (ctx : Context) (i j dx : Nat) (u : Bool)
    (hi : i < 2^256) (hj : j < 2^256) :
    s.quote ctx (signed i) (signed j) dx u =
    if (i < 3 ∧ j < 3 ∧ i ≠ j) ∧ (u ∨ dx >>> 197 = 0) then
      (do let a ← (liftM (s.amp ctx.time) : DSL.Fixed.Flow Nat)
          liftM (getDy s.balances a s.fee i j dx u))
    else .fail := by
  unfold Pool.quote
  rw [wireIndex hi,wireIndex hj]
  cases amp : s.amp ctx.time with
  | none => simp [Bind.bind,DSL.Fixed.Flow.bind]
  | some a =>
    by_cases h : i < 3 ∧ j < 3 ∧ i ≠ j
    · simp [h.1,h.2.1,h.2.2,Bind.bind,DSL.Fixed.Flow.bind]
      rintro rfl bad
      rw [huge _ _ _ _ _ _ bad]
      rfl
    simp [h,Bind.bind,DSL.Fixed.Flow.bind]
    split <;> try rfl
    split <;> try rfl
    simp [DSL.Fixed.Flow.bind]
    rw [badPair _ _ _ _ _ _ _ h]
    rfl

end FormalEVM.ThreePool

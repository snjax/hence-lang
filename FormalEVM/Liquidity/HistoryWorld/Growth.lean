import FormalEVM.DSL.Examples.LiquidityEpochs
import FormalEVM.Liquidity.HistoryWorld.Rights

namespace FormalEVM.Liquidity.HistoryWorld.Growth
open World World.Execution DSL.Examples.Liquidity
set_option maxRecDepth 13000

variable {k : Scopes} {j final : State} {z last : System}
  {calls : List Invocation} {rs : List Outcome}

/-- Unpack the two reserves and total LP supply directly from storage.
    Token balances, including unsolicited deposits, play no part in this price. -/
def snapshot (j : State) : Mark :=
  let st := (project j 256).current
  ⟨st 0 % 2^128,st 0 >>> 128,st 1⟩

theorem snapshot_eq (h : Linked k j z) : snapshot j = mark z.pool := by
  simp only [snapshot,h.pool.reserves,h.pool.issued,V1.unpackHigh _ h.bounds.low]
  rw [V1.packedReserves,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h.bounds.low]
  rfl

/-- Journal after at most i receipts. Transaction group boundaries are
    allowed anywhere in the slice. -/
def atIndex : State → List Outcome → Nat → State
  | j,[],_ => j
  | j,_,0 => j
  | _,r::rs,i+1 => atIndex r.pending rs i

theorem atIndex_add (j : State) (rs : List Outcome) (i n : Nat) :
    atIndex j rs (i+n) = atIndex (atIndex j rs i) (rs.drop i) n := by
  induction i generalizing j rs with
  | zero => cases rs <;> simp [atIndex]
  | succ i ih =>
    cases rs with
    | nil => simp [atIndex]
    | cons r rs => simpa only [Nat.succ_add,atIndex,List.drop_succ_cons] using ih r.pending rs

private theorem cut (trace : Explains (Linked k) (Step Pool k) calls j z rs final last) :
    ∀ i, ∃ mid,
      Explains (Linked k) (Step Pool k) (calls.take i) j z (rs.take i) (atIndex j rs i) mid ∧
      Explains (Linked k) (Step Pool k) (calls.drop i) (atIndex j rs i) mid (rs.drop i)
        final last := by
  induction trace with
  | nil h =>
    intro i
    exact ⟨_,by simpa [atIndex] using Explains.nil (step := Step Pool k) h,
      by simpa [atIndex] using Explains.nil (step := Step Pool k) h⟩
  | cons pre entry exec proof tail ih =>
    intro i
    cases i with
    | zero => exact ⟨_,.nil pre,.cons pre entry exec proof tail⟩
    | succ i =>
      obtain ⟨mid,l,r⟩ := ih i
      exact ⟨mid,.cons pre entry exec proof l,r⟩

private theorem first (trace : Explains (Linked k) (Step Pool k) calls j z rs final last) :
    Linked k j z := by cases trace <;> assumption

def window (calls : List Invocation) (rs : List Outcome) (i n : Nat) :=
  labels ((calls.drop i).take n) ((rs.drop i).take n)

def atMark : Mark → List Outcome → Nat → Mark
  | a,[],_ => a
  | a,_,0 => a
  | _,r::rs,i+1 => atMark (snapshot r.pending) rs i

/-- The observer needs only receipts. At index zero slots zero and one
    are blank by the deployment proof. -/
def observe := atMark ⟨0,0,0⟩

theorem observed (j : State) (rs : List Outcome) (i : Nat)
    (vacant : snapshot j = ⟨0,0,0⟩) : observe rs i = snapshot (atIndex j rs i) := by
  rw [observe,← vacant]
  clear vacant
  induction i generalizing j rs with
  | zero => cases rs <;> rfl
  | succ i ih =>
    cases rs with
    | nil => rfl
    | cons r rs => exact ih r.pending rs

/-- Every interval, including those starting or ending in a failed
    transaction, with no requirement that the LP holders be unchanged. -/
theorem interval (run : Explains (Linked k) (Step Pool k) calls j z rs final last)
    (i n : Nat) : (snapshot (atIndex j rs i)).Report (window calls rs i n)
      (snapshot (atIndex j rs (i+n))) := by
  obtain ⟨_,_,tail⟩ := cut run i
  obtain ⟨_,part,suffix⟩ := cut tail n
  rw [atIndex_add,snapshot_eq (first part),snapshot_eq (first suffix)]
  exact (activity part).report (first part).valid.pool.valid

theorem skip (other : ∀ i ∈ calls, i.frame.owner ≠ 256) : labels calls rs = [] := by
  induction calls generalizing rs with
  | nil => rfl
  | cons i rest ih =>
    have away := other i (by simp)
    have tail := ih (rs := rs.tail) fun x mem => other x (List.mem_cons_of_mem _ mem)
    cases rs with
    | nil => rfl
    | cons a rs =>
      simp only [labels,requests,away,false_and,↓reduceIte]
      exact tail

end FormalEVM.Liquidity.HistoryWorld.Growth

namespace FormalEVM.Liquidity.Creation
open World World.Execution HistoryWorld HistoryWorld.Growth DSL.Examples.Liquidity
set_option maxRecDepth 13000

variable {pool left right : Request} {calls : List Invocation} {rs : List Outcome} {final : State}

/-- Byte-level certificate over every contiguous window of one actual
    execution starting with all three creation programs. Epoch boundaries,
    the rational order, and the strictness decision are observable without
    access to any Lean model state or external interaction witnesses. -/
theorem growth (ok : preflight pool left right calls = true)
    (run : execute pool left right calls = some (rs,final)) (i n : Nat) :
    (observe rs i).Report (window calls rs i n) (observe rs (i+n)) := by
  obtain ⟨j,last,steps,_⟩ := explained ok run
  have zero : snapshot j = ⟨0,0,0⟩ := snapshot_eq (first steps)
  rw [observed j rs i zero,observed j rs (i+n) zero]
  exact interval steps i n

/-- Direct token transactions, including donations to address 256,
    cannot increase this metric, even by one unit of rounding. -/
theorem donations (ok : preflight pool left right calls = true)
    (run : execute pool left right calls = some (rs,final)) (i n : Nat)
    (onlyAssets : ∀ f ∈ (calls.drop i).take n, f.frame.owner ≠ 256) :
    observe rs (i+n) = observe rs i :=
  (growth ok run i n).untouched (Growth.skip onlyAssets)

end FormalEVM.Liquidity.Creation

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

/-- The raw observations and requests have a single DSL activity witness. -/
theorem projection (run : Explains (Linked k) (Step Pool k) calls j z rs final last)
    (i n : Nat) : ∃ s t, Valid s ∧ Activity s (window calls rs i n) t ∧
      snapshot (atIndex j rs i) = mark s ∧ snapshot (atIndex j rs (i+n)) = mark t := by
  obtain ⟨_,_,tail⟩ := cut run i
  obtain ⟨_,part,suffix⟩ := cut tail n
  rw [atIndex_add]
  exact ⟨_,_,(first part).valid.pool.valid,activity part,
    snapshot_eq (first part),snapshot_eq (first suffix)⟩

/-- Every interval, including those starting or ending in a failed
    transaction, with no requirement that the LP holders be unchanged. -/
theorem interval (run : Explains (Linked k) (Step Pool k) calls j z rs final last)
    (i n : Nat) : (snapshot (atIndex j rs i)).Report (window calls rs i n)
      (snapshot (atIndex j rs (i+n))) := by
  obtain ⟨s,t,pre,steps,before,after⟩ := projection run i n
  rw [before,after]
  exact steps.report pre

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


theorem single (calls : List Invocation) (rs : List Outcome) (i : Nat) :
    window calls rs i 1 = [] ∨ ∃ q, window calls rs i 1 = [q] := by
  unfold window labels
  cases calls.drop i <;> cases rs.drop i <;>
    simp only [List.take_succ_cons,List.take_zero,List.take_nil,requests,List.map_nil,
      List.append_nil,true_or]
  split
  · cases router.lookup _ <;> simp
  · simp

theorem window_cons (calls : List Invocation) (rs : List Outcome) (i n : Nat) :
    window calls rs i (n+1) = window calls rs i 1 ++ window calls rs (i+1) n := by
  unfold window labels
  rw [← List.drop_drop,← List.drop_drop (l := rs)]
  have empty (xs : List Invocation) : requests xs [] = [] := by cases xs <;> rfl
  cases calls.drop i <;> cases rs.drop i <;>
    simp only [List.take_succ_cons,List.take_zero,List.take_nil,List.drop_succ_cons,
      List.drop_zero,List.drop_nil,empty,requests,List.map_nil,List.append_nil]
  split <;> simp

end FormalEVM.Liquidity.HistoryWorld.Growth

namespace FormalEVM.Liquidity.Creation
open World World.Execution HistoryWorld HistoryWorld.Growth DSL.Examples.Liquidity
set_option maxRecDepth 13000

variable {pool left right : Request} {calls : List Invocation} {rs : List Outcome} {final : State}

theorem projection (ok : preflight pool left right calls = true)
    (run : execute pool left right calls = some (rs,final)) (i n : Nat) :
    ∃ s t, Valid s ∧ Activity s (window calls rs i n) t ∧
      observe rs i = mark s ∧ observe rs (i+n) = mark t := by
  obtain ⟨j,last,steps,_⟩ := explained ok run
  have zero : snapshot j = ⟨0,0,0⟩ := snapshot_eq (first steps)
  rw [observed j rs i zero,observed j rs (i+n) zero]
  exact Growth.projection steps i n

/-- Byte-level certificate over every contiguous window of one actual
    execution starting with all three creation programs. Epoch boundaries,
    the rational order, and the strictness decision are observable without
    access to any Lean model state or external interaction witnesses. -/
theorem growth (ok : preflight pool left right calls = true)
    (run : execute pool left right calls = some (rs,final)) (i n : Nat) :
    (observe rs i).Report (window calls rs i n) (observe rs (i+n)) := by
  obtain ⟨s,t,pre,steps,before,after⟩ := projection ok run i n
  rw [before,after]
  exact steps.report pre

/-- Direct token transactions, including donations to address 256,
    cannot increase this metric, even by one unit of rounding. -/
theorem donations (ok : preflight pool left right calls = true)
    (run : execute pool left right calls = some (rs,final)) (i n : Nat)
    (onlyAssets : ∀ f ∈ (calls.drop i).take n, f.frame.owner ≠ 256) :
    observe rs (i+n) = observe rs i :=
  (growth ok run i n).untouched (Growth.skip onlyAssets)

/-- A single deployed invocation enters an epoch exactly on a successful
    seed, and leaves one exactly on redemption of the entire supply. -/
theorem boundary (ok : preflight pool left right calls = true)
    (run : execute pool left right calls = some (rs,final)) (i : Nat) :
    let a := observe rs i
    let b := observe rs (i+1)
    let qs := window calls rs i 1
    (a.supply = 0 ∧ b.Active ↔ ∃ q, qs = [q] ∧ q.name = "seed") ∧
    (a.Active ∧ b.supply = 0 ↔
      ∃ q, qs = [q] ∧ q.name = "remove" ∧ q.args.head? = some a.supply) := by
  have h := growth ok run i 1
  rcases single calls rs i with nil | ⟨q,one⟩
  · simp [nil,h.untouched nil,Mark.Active]
    omega
  · simp only [one,List.cons.injEq,and_true,exists_eq_left']
    exact ⟨(h.boundary q one).1.symm,(h.boundary q one).2.1⟩

private theorem free_iff (ok : preflight pool left right calls = true)
    (run : execute pool left right calls = some (rs,final)) (i : Nat) :
    Mark.Unbroken (window calls rs i 1) ↔
      ¬((observe rs i).supply = 0 ∧ (observe rs (i+1)).Active) := by
  rw [(boundary ok run i).1]
  rcases single calls rs i with nil | ⟨q,one⟩
  · simp [nil,Mark.Unbroken]
  · simp [one,Mark.Unbroken]

/-- The successful-label test used by the growth theorem characterizes
    precisely the intervals whose entire raw trajectory has positive
    supply. This includes failed requests and direct token calls. -/
theorem live_iff (ok : preflight pool left right calls = true)
    (run : execute pool left right calls = some (rs,final)) (i n : Nat) :
    Mark.Unbroken (window calls rs i n) ∧ (observe rs (i+n)).Active ↔
      ∀ m ≤ n, (observe rs (i+m)).Active := by
  induction n generalizing i with
  | zero =>
    have nil : window calls rs i 0 = [] := by simp [window,HistoryWorld.labels,HistoryWorld.requests]
    simp [nil,Mark.Unbroken]
  | succ n ih =>
    have split (a b : List LPCall) :
        Mark.Unbroken (a ++ b) ↔ Mark.Unbroken a ∧ Mark.Unbroken b :=
      List.forall_mem_append
    rw [window_cons,split,and_assoc,show i+(n+1)=i+1+n by omega,ih (i+1),free_iff ok run]
    constructor
    · rintro ⟨prior,rest⟩ m small
      cases m with
      | zero => exact Nat.pos_of_ne_zero fun z => prior ⟨z,rest 0 (by omega)⟩
      | succ m =>
        rw [show i+(m+1)=i+1+m by omega]
        exact rest m (by omega)
    · intro all
      refine ⟨fun impossible => Nat.ne_of_gt (all 0 (by omega)) impossible.1,?_⟩
      intro m bound
      rw [show i+1+m=i+(m+1) by omega]
      exact all _ (by omega)

/-- XY/S² cannot fall between two points of the same epoch. Strictness
    can be decided by one scan of the successful ABI requests using the
    opening rates only. Equality also fixes the two individual rates. -/
theorem rate (ok : preflight pool left right calls = true)
    (run : execute pool left right calls = some (rs,final)) (i n : Nat)
    (live : ∀ m ≤ n, 0 < (observe rs (i+m)).supply) :
    let a := observe rs i
    let b := observe rs (i+n)
    let requests := window calls rs i n
    a.x * a.y * b.supply^2 ≤ b.x * b.y * a.supply^2 ∧
    (a.x * a.y * b.supply^2 < b.x * b.y * a.supply^2 ↔ requests.any a.charges = true) ∧
    (a.x * a.y * b.supply^2 = b.x * b.y * a.supply^2 ↔
      a.x * b.supply = b.x * a.supply ∧ a.y * b.supply = b.y * a.supply) := by
  obtain ⟨free,last⟩ := (live_iff ok run i n).mpr live
  obtain ⟨_,weak,higher,equal⟩ := (growth ok run i n).epoch free last
  exact ⟨weak,higher,fun same => equal (Nat.not_lt_of_ge (Nat.le_of_eq same.symm)),
    fun h => Mark.Flat.value h⟩

end FormalEVM.Liquidity.Creation

import FormalEVM.DSL.Checked.Solver
import FormalEVM.IR.Checked.Within
import FormalEVM.IR.Checked.Validate
import FormalEVM.IR.Checked.Cursor

/-! A first-order bounded iteration. The loop invariant requires the body
    to leave a new value above the exact old stack, including the private
    countdown slot. No proof about the particular update is required. -/
namespace FormalEVM.IR.Checked.Loop
open DSL.Checked (Expr iterateTo)
open EVM IR.Region
set_option maxHeartbeats 750000

/-- The changing value is on top, the counter is hidden at stack index 1. -/
def shift : Expr → Expr
  | .arg 0 => .arg 0
  | .arg (i+1) => .arg (i+2)
  | .lit x => .lit x
  | .bin b x y => .bin b (shift x) (shift y)
  | .test b x y => .test b (shift x) (shift y)

theorem shift_eval (e : Expr) (v k : Nat) (xs : List Nat) :
    (shift e).eval (v::k::xs) = e.eval (v::xs) := by
  induction e with
  | arg n => cases n <;> rfl
  | lit _ => rfl
  | bin b x y ix iy | test b x y ix iy => simp only [shift, Expr.eval, ix, iy]

def keep (n : Nat) (e : Expr) (plan : List Step) : Bool :=
  acceptsTo (shift e) (inputs (n+2)) plan (inputs (n+2))

def cleanup (n : Nat) : List Step := .swap (n+1) :: List.replicate (n+1) .pop

def cleanGas (reject : Nat) (xs : List Nat) (w k : Nat) :=
  finishGas reject ((cleanup xs.length).map Step.op) (w::k::xs) (some w)

def check (c : Bytes) (reject entry n eps : Nat) (e : Expr) (plan : List Step) : Bool :=
  let ops := plan.map Step.op
  let branch := Ops.stop reject (entry+1) ops
  decide (n ≤ 15) && label c entry && Cursor.check c reject (entry+1) (n+2) ops &&
  keep n e plan && Within.advance c branch entry eps &&
  finish c reject (Within.nextPC branch entry eps) (n+2) ((cleanup n).map Step.op) &&
  accepts (.arg 0) (cleanup n) (inputs (n+2))

def gas (reject entry eps : Nat) (e : Expr) (plan : List Step) (xs : List Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, v =>
    1 + (Ops.gas reject (plan.map Step.op) (v::(k+1)::xs) +
      ((e.eval (v::xs)).map fun w =>
        Within.advanceFee entry eps + if (v ≤ w+eps ∧ w ≤ v+eps) ∨ k = 0 then cleanGas reject xs w k
          else gas reject entry eps e plan xs k w).getD 0)

variable {c : Bytes} {i : Input} {m : EVM.Bytes} {tail xs : List Nat}
  {reject ret pc entry v k eps : Nat} {e : Expr} {plan : List Step}

theorem preserve (ok : keep xs.length e plan = true) (v k : Nat) :
    Ops.run (plan.map Step.op) (v::k::xs) =
      (do let w ← e.eval (v::xs); return w::v::k::xs) := by
  have ⟨known,eq⟩ := initial (v::k::xs)
  have p := reflectsTo ok known
  simp only [List.length_cons] at eq
  rw [eq,shift_eval] at p
  exact p

theorem clean (valid : reject ∈ jumpdests c) (target : ret ∈ jumpdests c)
    (room : tail.length + 25 ≤ 1024) (words : Words (v::k::xs))
    (body : finish c reject pc (xs.length+2) ((cleanup xs.length).map Step.op) = true)
    (ok : accepts (.arg 0) (cleanup xs.length) (inputs (xs.length+2)) = true) :
    Returned c i m tail reject ret pc (v::k::xs) (cleanGas reject xs v k) (some v) := by
  have ⟨known,eq⟩ := initial (v::k::xs)
  have p := reflects ok known
  simp only [List.length_cons] at eq
  rw [eq] at p
  exact ended body valid target room words p

theorem path (valid : reject ∈ jumpdests c) (target : ret ∈ jumpdests c)
    (room : tail.length + 25 ≤ 1024)
    (body : check c reject entry xs.length eps e plan = true)
    (pos : 0 < k) (bound : k ≤ 255) (words : Words (v::k::xs)) :
    Returned c i m tail reject ret entry (v::k::xs)
      (gas reject entry eps e plan xs k v) (iterateTo e xs eps k v) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, ← Cursor.check_eq] at body
  obtain ⟨⟨⟨⟨⟨⟨width,start⟩,ops⟩,keep⟩,test⟩,done⟩,finish⟩ := body
  induction k generalizing v with
  | zero => omega
  | succ k ih =>
    have run := Ops.path (i:=i) (m:=m) (tail:=ret::tail) valid (by simp;omega) words ops
    rw [preserve keep] at run
    rw [gas,iterateTo]
    refine Returned.before (dest:=entry+1) (ys:=v::(k+1)::xs) (paid:=1) ?_
      (label.path start (by simp;omega))
    refine Runs.after (stack:=fun w => w::v::(k+1)::xs) run ?_
    intro w _ fit
    simp only [words_cons] at fit
    obtain ⟨ww,wv,_,wc⟩ := fit
    have branch := Within.advancePath (i:=i) (m:=m) (k:=k) (tail:=xs++ret::tail)
      (by simp;omega) (by omega) wv ww test (label.valid start)
    have wk : k < modulus := Nat.lt_of_lt_of_le (show k < 255 by omega) (by decide)
    have good : Words (w::k::xs) := by simp [ww,wk,wc]
    by_cases stop : (v ≤ w+eps ∧ w ≤ v+eps) ∨ k = 0
    · rw [ite_eq_left stop] at branch
      simp only [ite_eq_left stop]
      exact (clean valid target room good done finish).before branch
    · rw [ite_eq_right stop] at branch
      simp only [ite_eq_right stop]
      exact (ih (v:=w) (by omega) (by omega) good).before branch

/-- Single entry, separate from the jump target in the iteration. The
    counter is installed by the code, never by an unproved ABI assumption. -/
def block (c : Bytes) (pc reject n limit : Nat) (e : Expr) (plan : List Step) (eps : Nat := 1) : Bool :=
  decide (reject ∈ jumpdests c ∧ 1 ≤ limit ∧ limit ≤ 255 ∧ 1 ≤ n ∧ n ≤ 16) &&
  label c pc && sees c (pc+1) [.lit 1 limit,.op 0x90] &&
  check c reject (pc+4) (n-1) eps e plan

def cost (pc reject limit : Nat) (e : Expr) (plan : List Step) (a : List Nat) (eps : Nat := 1) : Nat :=
  match a with
  | [] => 0
  | v::xs => 7 + gas reject (pc+4) eps e plan xs limit v

def result (limit : Nat) (e : Expr) (a : List Nat) (eps : Nat := 1) : Option Nat :=
  match a with
  | [] => none
  | v::xs => iterateTo e xs eps limit v

variable {arity limit : Nat} {a : List Nat}

theorem sound (ok : block c pc reject arity limit e plan eps = true)
    (count : a.length = arity) (words : Words a)
    (target : ret ∈ jumpdests c) (room : tail.length + 25 ≤ 1024) :
    Returned c i m tail reject ret pc a (cost pc reject limit e plan a eps) (result limit e a eps) := by
  subst arity
  simp only [block,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨valid,pos,bound,nonempty,width⟩,start⟩,⟨h,t⟩,s,_⟩,body⟩ := ok
  cases a with
  | nil => contradiction
  | cons v xs =>
    simp only [List.length_cons,Nat.add_sub_cancel] at width body
    have wk : limit < modulus := Nat.lt_of_le_of_lt bound (by decide)
    have good : Words (v::limit::xs) := by simpa only [words_cons,wk,true_and] using words
    refine (path (i:=i) (m:=m) valid target room body pos bound good).before (paid:=7) ?_
    refine (label.path start (by simp;omega)).trans (extra:=6) ?_
    refine Path.first (Proof.Steps.push1 h t) (by simp;omega) ?_
    refine Path.first (g:=3) ?_ (by simp;omega) (.refl _)
    simp only [step,s];rfl

open World World.Execution

theorem execute {p : Process} (ok : block (image p) pc reject arity limit e plan eps = true)
    (cpu : p.cpu = ⟨pc,a++ret::tail,m⟩) (count : a.length = arity) (words : Words a)
    (deny : Gate.Deny (image p) reject) (target : ret ∈ jumpdests (image p))
    (room : tail.length + 25 ≤ 1024) (j : State) :
    Execution.eval j p =
      dispatch j p ret tail (cost pc reject limit e plan a eps) (result limit e a eps) :=
  (sound ok count words target room).eval cpu deny j

end FormalEVM.IR.Checked.Loop

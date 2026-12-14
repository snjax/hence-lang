import FormalEVM.DSL.Semantics

/- A proof rule for arbitrary ordered prefixes of pure preconditions.
   Arguments are indexed by their actual ABI position, independently of
   the ledger action and of the spelling of the parameter. -/
namespace FormalEVM.DSL.Ledger

inductive Operand
  | arg (index : Nat)
  | sender
  | lit (n : Nat)
  | addr (n : Nat)
  deriving Repr, DecidableEq

inductive Comparison
  | eq | ne | lt | le
  deriving Repr, DecidableEq

structure Condition where
  cmp : Comparison
  left : Operand
  right : Operand
  deriving Repr, DecidableEq

namespace Operand

def read : Expr → Option Operand
  | .arg i => some (.arg i)
  | .sender => some .sender
  | .lit n => some (.lit n)
  | .addr n => some (.addr n)
  | _ => none

def expr : Operand → Expr
  | .arg i => .arg i
  | .sender => .sender
  | .lit n => .lit n
  | .addr n => .addr n

def value (caller : Nat) (args : List Nat) : Operand → Nat
  | .arg i => args[i]?.getD 0
  | .sender => caller
  | .lit n | .addr n => n

def fits (arity : Nat) : Operand → Bool
  | .arg i => decide (i < arity)
  | .sender => true
  | .lit n => decide (n < 2^256)
  | .addr n => decide (n < 2^160)

theorem eval {a : Operand} {c : Context} (h : a.fits c.args.length = true) :
    a.expr.eval c = some (a.value c.sender c.args) := by
  cases a <;> simp [fits,expr,Expr.eval,value] at *
  rw [List.getElem?_eq_getElem h]; rfl

end Operand

namespace Comparison

def expr (x y : Expr) : Comparison → Expr
  | .eq => .eq x y
  | .ne => .ne x y
  | .lt => .lt x y
  | .le => .le x y

def test (x y : Nat) : Comparison → Bool
  | .eq => decide (x = y)
  | .ne => decide (x ≠ y)
  | .lt => decide (x < y)
  | .le => decide (x ≤ y)

end Comparison

namespace Condition

def read : Rule → Option Condition
  | ⟨[],.require (.eq x y) none⟩ => return ⟨.eq, ← Operand.read x, ← Operand.read y⟩
  | ⟨[],.require (.ne x y) none⟩ => return ⟨.ne, ← Operand.read x, ← Operand.read y⟩
  | ⟨[],.require (.lt x y) none⟩ => return ⟨.lt, ← Operand.read x, ← Operand.read y⟩
  | ⟨[],.require (.le x y) none⟩ => return ⟨.le, ← Operand.read x, ← Operand.read y⟩
  | _ => none

def take : List Rule → List Condition × List Rule
  | [] => ([],[])
  | r :: rs => match read r with
    | none => ([],r::rs)
    | some x => let (ys,rest) := take rs; (x::ys,rest)

def rule (g : Condition) : Rule := ⟨[],.require (g.cmp.expr g.left.expr g.right.expr) none⟩

def fits (arity : Nat) (g : Condition) := g.left.fits arity && g.right.fits arity

def test (caller : Nat) (args : List Nat) (g : Condition) : Bool :=
  g.cmp.test (g.left.value caller args) (g.right.value caller args)

def attach (gs : List Condition) (m : Method) := {m with body := gs.map rule ++ m.body}

private theorem step (c : Context) (g : Condition) (h : g.fits c.args.length = true) :
    Frame.step c {} g.rule = some (if g.test c.sender c.args then {} else ({} : Frame).fail) := by
  obtain ⟨p,a,b⟩ := g
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
  have le := Operand.eval (c := {c with responses := []}) l
  have re := Operand.eval (c := {c with responses := []}) r
  cases p <;>
    simp [Frame.step,rule,enabled,Frame.apply,Comparison.expr,Expr.eval,le,re,
      test,Comparison.test,Failure.fromNotice] <;> split <;> simp_all <;> omega

private theorem stopped (c : Context) (rs : List Rule) :
    rs.foldlM (Frame.step c) ({} : Frame).fail = some ({} : Frame).fail := by
  induction rs with
  | nil => rfl
  | cons r rs ih => exact ih

private theorem fold (c : Context) (rs : List Rule) (gs : List Condition)
    (h : gs.all (fits c.args.length) = true) :
    (gs.map rule ++ rs).foldlM (Frame.step c) {} =
      if gs.all (test c.sender c.args) then rs.foldlM (Frame.step c) {}
      else some ({} : Frame).fail := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    rw [List.map_cons,List.cons_append,List.foldlM_cons,step c g h.1,List.all_cons]
    cases g.test c.sender c.args
    · exact stopped c _
    · exact ih h.2

/-- A failing precondition consumes no reply, performs no update and emits no log.
    Successful preconditions hand over exactly the original context. -/
theorem execute (gs : List Condition) (m : Method) (c : Context)
    (h : gs.all (fits m.inputs.length) = true) :
    (attach gs m).execute c [] = if gs.all (test c.sender c.args) then m.execute c []
      else some {result := .failure .empty} := by
  by_cases ok : m.toSignature.accepts c.args = true
  · have len := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).1
    rw [len] at h
    simp only [attach,Method.execute,ok,Bool.not_true,Bool.false_eq_true,↓reduceIte]
    rw [fold c m.body gs h]
    cases gs.all (test c.sender c.args) <;> rfl
  · cases gs.all (test c.sender c.args) <;> simp [attach,Method.execute,ok]
end Condition
end FormalEVM.DSL.Ledger

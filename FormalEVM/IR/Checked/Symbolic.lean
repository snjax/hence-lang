import FormalEVM.IR.Checked.Program

/-! Translation validation of stack schedules. A fault must come from a
    subexpression of the strict source term. This rules out speculative
    faults even when an optimizer discards the offending result. -/
namespace FormalEVM.IR.Checked
open DSL.Checked (Expr)

def occurs (sub : Expr) : Expr → Bool
  | .bin b x y => decide (sub = Expr.bin b x y) || occurs sub x || occurs sub y
  | .test b x y => decide (sub = Expr.test b x y) || occurs sub x || occurs sub y
  | t => decide (sub = t)

theorem fault {sub root : Expr} {a : List Nat} (has : occurs sub root = true)
    (bad : sub.eval a = none) : root.eval a = none := by
  induction root with
  | arg i | lit i => simp only [occurs,decide_eq_true_eq] at has; exact has ▸ bad
  | bin b x y ix iy | test b x y ix iy =>
    simp only [occurs,Bool.or_eq_true,decide_eq_true_eq] at has
    rcases has with (e|left)|right
    · exact e ▸ bad
    · simp [Expr.eval,ix left]
    · simp [Expr.eval,iy right]

/-- Only the second field of calc is a proof hint. It permits commuting
    the top two arguments of ADD and MUL without emitting SWAP. -/
inductive Step where
  | const (width n : Nat)
  | dup (k : Nat)
  | swap (k : Nat)
  | pop
  | calc (op : Bin) (flip : Bool)
  | quotient
  | test (op : DSL.Checked.Test)
  deriving Repr

def Step.op : Step → Op
  | .const 0 n => .push n
  | .const w n => .literal w n
  | .dup k => .dup k
  | .swap k => .swap k
  | .pop => .pop
  | .calc b _ => .bin b
  | .quotient => .raw .div
  | .test .eq => .raw .eq
  | .test .lt => .raw .lt

def Step.symbol (root : Expr) : Step → List Expr → Option (List Expr)
  | .const _ n, s => some (.lit n :: s)
  | .dup k, s => do return (← s[k-1]?) :: s
  | .swap k, x::s => do return ((← (x::s)[k]?)::s).set k x
  | .pop, _::s => some s
  | .calc b rev, x::y::s =>
    let node := if rev then Expr.bin b y x else Expr.bin b x y
    if (!rev || decide (b = .add ∨ b = .mul)) && occurs node root then some (node::s) else none
  | .test b, x::y::s => some (.test b x y::s)
  | .quotient, x::(.lit (n+1))::s => some (.bin .div x (.lit (n+1)) :: s)
  | _, _ => none

def Known (a : List Nat) (s : List Expr) := ∀ e ∈ s, e.eval a ≠ none

def val (a : List Nat) (e : Expr) := (e.eval a).getD 0

def vals (a : List Nat) (s : List Expr) := s.map (val a)

variable {a : List Nat} {root x y : Expr} {s t : List Expr} {k : Nat}

private theorem available (h : Known a (x::s)) : x.eval a = some (val a x) := by
  have ok := h x (by simp)
  unfold val
  cases he : x.eval a with
  | none => contradiction
  | some n => rfl

private theorem rest (h : Known a (x::s)) : Known a s :=
  fun e he => h e (List.mem_cons_of_mem _ he)

private theorem known_cons (h : Known a s) (ok : x.eval a ≠ none) : Known a (x::s) := by
  intro e he
  rcases List.mem_cons.mp he with rfl|mem
  · exact ok
  · exact h e mem

private theorem calc_value {b : Bin} {rev : Bool} (comm : !rev || decide (b = .add ∨ b = .mul))
    (h : Known a (x::y::s)) :
    Expr.eval a (if rev then Expr.bin b y x else Expr.bin b x y) = b.eval (val a x) (val a y) := by
  cases rev
  · simp [Expr.eval,available h,available (rest h)]
  · simp at comm
    rcases comm with rfl|rfl
    · simp [Expr.eval,available h,available (rest h),DSL.Checked.Bin.eval,DSL.Checked.add,Nat.add_comm]
    · simp [Expr.eval,available h,available (rest h),DSL.Checked.Bin.eval,DSL.Checked.mul,Nat.mul_comm]

private theorem calc_case {b : Bin} {rev : Bool}
    (comm : (!rev || decide (b = .add ∨ b = .mul)) = true)
    (has : occurs (if rev then Expr.bin b y x else Expr.bin b x y) root = true)
    (h : Known a (x::y::s)) :
    let t := (if rev then Expr.bin b y x else Expr.bin b x y)::s
    ((Step.calc b rev).op.exec (vals a (x::y::s)) = some (vals a t) ∧ Known a t) ∨
      ((Step.calc b rev).op.exec (vals a (x::y::s)) = none ∧ root.eval a = none) := by
    dsimp only
    have eq := calc_value (b:=b) (rev:=rev) comm h
    simp only [Step.op,Op.exec,Op.run,vals,List.map_cons,← eq]
    generalize he : (if rev then Expr.bin b y x else Expr.bin b x y) = e at *
    cases ev : e.eval a with
    | none => exact Or.inr ⟨rfl,fault has ev⟩
    | some z =>
      left
      exact ⟨by simp [val,ev],known_cons (rest (rest h)) (by simp [ev])⟩

theorem Step.advance {o : Step} (step : o.symbol root s = some t) (h : Known a s) :
    (o.op.exec (vals a s) = some (vals a t) ∧ Known a t) ∨
      (o.op.exec (vals a s) = none ∧ root.eval a = none) := by
  cases o with
  | const w n =>
    simp [symbol] at step
    subst t
    left
    refine ⟨?_,known_cons h (by simp [Expr.eval])⟩
    cases w <;> rfl
  | dup k =>
    cases get : s[k-1]? with
    | none => simp [symbol,get] at step
    | some x =>
      simp [symbol,get] at step
      subst t
      left
      refine ⟨?_,known_cons h (h x (List.mem_of_getElem? get))⟩
      simp [op,Op.exec,Op.run,vals,List.getElem?_map,get]
  | swap k =>
    cases s with
    | nil => simp [symbol] at step
    | cons x s =>
      cases get : (x::s)[k]? with
      | none => simp [symbol,get] at step
      | some y =>
        simp [symbol,get] at step
        subst t
        left
        constructor
        · simp only [op,Op.exec,Op.run,vals,List.map_cons,List.map_set]
          rw [← List.map_cons,List.getElem?_map,get]
          rfl
        · intro e he
          rcases List.mem_or_eq_of_mem_set he with mem|rfl
          · exact known_cons (rest h) (h y (List.mem_of_getElem? get)) e mem
          · exact h e (by simp)
  | pop =>
    cases s with
    | nil => simp [symbol] at step
    | cons x s =>
      simp [symbol] at step
      subst t
      exact Or.inl ⟨rfl,rest h⟩
  | «calc» b rev =>
    obtain _|⟨x,_|⟨y,z⟩⟩ := s <;> try simp [symbol] at step
    obtain ⟨⟨comm,has⟩,rfl⟩ := step
    exact calc_case (rev:=rev) (b:=b) (by simpa using comm) has h
  | test b =>
    obtain _|⟨x,_|⟨y,z⟩⟩ := s <;> simp [symbol] at step
    subst t
    have ev : Expr.eval a (.test b x y) = some (b.eval (val a x) (val a y)) := by
      simp [Expr.eval,available h,available (rest h)]
    left
    refine ⟨?_,known_cons (rest (rest h)) (by simp [ev])⟩
    simp only [vals,List.map_cons]
    change _ = some ((Expr.eval a _).getD 0 :: _)
    rw [ev]
    cases b <;> rfl
  | quotient =>
    obtain _|⟨x,_|⟨y,z⟩⟩ := s <;> try simp [symbol] at step
    cases y with
    | arg | bin | test => simp at step
    | lit n =>
      cases n with
      | zero => simp at step
      | succ n =>
        simp at step
        subst t
        have ev : Expr.eval a (.bin .div x (.lit (n+1))) = some (val a x / (n+1)) := by
          simp [Expr.eval,available h,DSL.Checked.Bin.eval,DSL.Checked.div]
        left
        refine ⟨?_,known_cons (rest (rest h)) (by simp [ev])⟩
        simp only [op,Op.exec,Op.run,vals,List.map_cons,Plain.word]
        change some (val a x / (n+1) :: _) = some ((Expr.eval a _).getD 0 :: _)
        rw [ev]
        rfl

end FormalEVM.IR.Checked

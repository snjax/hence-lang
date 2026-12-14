import FormalEVM.IR.Checked.Prepared
import FormalEVM.DSL.Source.Pipeline

/-! Link a batch, a counted iteration and the rest of a method on the
    operand stack. The dynamic inner return is proved to be the entry of
    the next checked block. No caller memory or extra storage is used. -/
namespace FormalEVM.IR.Checked.Pipeline
open EVM IR.Region
open DSL.Checked (gather Expr Stage)

structure Link where
  dest : Nat
  plan : Prepared.Plan

private def args (s : Stage) (l : Link) :=
  Wiring.args s.solve (Wiring.arrange s.solve l.plan.layout)

private def body (s : Stage) (l : Link) :=
  Wiring.body s.solve (Wiring.arrange s.solve l.plan.layout)

private def values (s : Stage) (l : Link) :=
  args s l ++ Expr.lit l.dest :: s.keep

private def parts (s : Stage) (l : Link) (a : List Nat) : Option (List Nat × List Nat) := do
  let ys ← gather a s.keep
  let xs ← gather a (args s l)
  return (xs,ys)

private def stack (dest : Nat) (p : List Nat × List Nat) := p.1 ++ dest :: p.2

private theorem append (a : List Nat) (xs ys : List Expr) :
    gather a (xs ++ ys) = (do return (← gather a xs) ++ (← gather a ys)) := by
  induction xs with
  | nil => simp [gather]
  | cons e xs ih =>
    simp only [List.cons_append,gather,ih]
    cases e.eval a <;> cases gather a xs <;> cases gather a ys <;> rfl

private theorem gathers (s : Stage) (l : Link) (a : List Nat) :
    gather a (values s l) = (do let p ← parts s l a; return stack l.dest p) := by
  simp only [values,append,gather,parts,Expr.eval]
  cases gather a s.keep <;> cases gather a (args s l) <;> rfl

private def result (s : Stage) (l : Link) (xs : List Nat) :=
  Loop.result s.solve.limit (body s l) xs s.solve.epsilon

private theorem project (s : Stage) (l : Link)
    (ok : Wiring.covers s.solve.fixed (Wiring.arrange s.solve l.plan.layout) = true)
    (a : List Nat) :
    s.eval a = (do let p ← parts s l a; return (← result s l p.1) :: p.2) := by
  simp only [Stage.eval,Wiring.project s.solve ok,parts,args,body,result]
  cases gather a s.keep <;>
    cases gather a (Wiring.args s.solve (Wiring.arrange s.solve l.plan.layout)) <;> rfl

def stageBlock (c : Bytes) (pc reject arity : Nat) (s : Stage) (l : Link) : Bool :=
  let ops := l.plan.setup.map Step.op
  let next := Ops.stop reject (pc+1) ops
  decide (arity ≤ 16 ∧ s.keep.length ≤ 15 ∧ reject ∈ jumpdests c ∧ l.dest ∈ jumpdests c) &&
  label c pc &&
  Wiring.covers s.solve.fixed (Wiring.arrange s.solve l.plan.layout) &&
  Cursor.check c reject (pc+1) arity ops &&
  Batch.accepts (values s l) l.plan.setup (inputs arity) &&
  Loop.block c next reject (args s l).length s.solve.limit (body s l)
    l.plan.update s.solve.epsilon

def stageGas (pc reject : Nat) (s : Stage) (l : Link) (a : List Nat)
    (more : List Nat → Nat) :=
  let ops := l.plan.setup.map Step.op
  let next := Ops.stop reject (pc+1) ops
  1 + (Ops.gas reject ops a + ((parts s l a).map fun p =>
    Loop.cost next reject s.solve.limit (body s l) l.plan.update p.1 s.solve.epsilon +
      ((result s l p.1).map fun v => more (v::p.2)).getD 0).getD 0)

variable {c : Bytes} {i : Input} {m : Bytes} {a tail xs ys : List Nat}
  {reject ret dest pc paid arity : Nat} {out : Option Nat}
  {more : List Nat → Nat} {next : List Nat → Option Nat}


private theorem composeParts {α : Type} {ps : Option α} {inputs : α → List Nat}
    {cost : α → Nat} {cont : α → Option (List Nat)} {beginPC : Nat}
    (prefixPath : Runs c i m tail reject (pc+1) a beginPC paid (do return inputs (← ps)))
    (first : Path c i ⟨pc,a++tail,m⟩ 1 ⟨pc+1,a++tail,m⟩)
    (rest : ∀ p, ps = some p → Words (inputs p) →
      Runs c i m tail reject beginPC (inputs p) dest (cost p) (cont p)) :
    Runs c i m tail reject pc a dest (1 + (paid+(ps.map cost).getD 0)) (ps >>= cont) := by
  cases ps with
  | none =>
    obtain ⟨r,n,h⟩ := prefixPath
    exact ⟨r,n,first.trans h⟩
  | some p =>
    obtain ⟨w,h⟩ := prefixPath
    have step := rest p rfl w
    change Runs _ _ _ _ _ _ _ _ (1 + (paid + cost p)) (cont p)
    cases he : cont p <;> rw [he] at step
    · obtain ⟨r,n,h'⟩ := step
      exact ⟨r,n,first.trans (h.trans h')⟩
    · exact ⟨step.1,first.trans (h.trans step.2)⟩

/-- A solver stage is also a reusable block for continuations with multiple
    outputs. It needs no outer dynamic return address. -/
theorem stageRuns {s : Stage} {l : Link}
    (ok : stageBlock c pc reject arity s l = true)
    (count : a.length = arity) (words : Words a)
    (room : tail.length + 40 ≤ 1024) :
    Runs c i m tail reject pc a l.dest (stageGas pc reject s l a (fun _ => 0)) (s.eval a) := by
  simp only [stageBlock,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨width,kept,valid,dest⟩,entry⟩,covers⟩,code⟩,shape⟩,loop⟩ := ok
  rw [project s l covers]
  unfold stageGas
  rw [← count] at code shape
  have run := Batch.path (i:=i) (m:=m) (tail:=tail) valid (by simp;omega) words code shape
  rw [gathers] at run
  refine composeParts (inputs:=stack l.dest) (ps:=parts s l a) run (label.path entry (by simp;omega)) ?_
  rintro ⟨xs,ys⟩ got w
  unfold parts at got
  cases hy : gather a s.keep <;> rw [hy] at got
  · contradiction
  cases hx : gather a (args s l) <;> rw [hx] at got
  · contradiction
  injection got with got
  cases got
  have len := Batch.length hy
  simp only [Words,stack,List.mem_append,List.mem_cons] at w
  have px : Words xs := fun x h => w x (.inl h)
  have py : Words ys := fun y h => w y (.inr (.inr h))
  have h := Loop.sound (i:=i) (m:=m) (tail:=ys++tail) loop (Batch.length hx) px
    dest (by simp;omega)
  cases he : result s l xs with
  | none =>
    change Returned _ _ _ _ _ _ _ _ _ (result s l xs) at h
    rw [he] at h
    simpa [Returned, Runs, stack] using h
  | some v =>
    change Returned _ _ _ _ _ _ _ _ _ (result s l xs) at h
    rw [he] at h
    simp only [Option.map_some,Option.getD_some,Nat.add_zero,Option.bind_eq_bind,
      Option.bind_some, pure, Runs, stack, List.append_assoc, List.cons_append]
    exact ⟨words_cons.mpr ⟨h.1,py⟩,h.2⟩

theorem stageCount {s : Stage} (got : s.eval a = some ys) :
    ys.length = s.keep.length + 1 := by
  rw [Stage.eval] at got
  obtain ⟨bs,h,t⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨_,_,res⟩ := Option.bind_eq_some_iff.mp t
  injection res with e
  subst ys
  simp [Batch.length h]

theorem stageCost {s : Stage} {l : Link}
    (ok : stageBlock c pc reject arity s l = true) :
    stageGas pc reject s l a more = stageGas pc reject s l a (fun _ => 0) +
      ((s.eval a).map more).getD 0 := by
  simp only [stageBlock,Bool.and_eq_true] at ok
  rw [project s l ok.1.1.1.2]
  unfold stageGas
  cases h : parts s l a with
  | none => simp
  | some p =>
    simp only [Option.map_some, Option.getD_some, Option.bind_eq_bind, Option.bind_some]
    cases result s l p.1 <;> simp [Nat.add_assoc]

theorem stageSound {s : Stage} {l : Link}
    (ok : stageBlock c pc reject arity s l = true)
    (count : a.length = arity) (words : Words a)
    (room : tail.length + 41 ≤ 1024)
    (cont : ∀ bs, bs.length = s.keep.length + 1 → Words bs →
      Returned c i m tail reject ret l.dest bs (more bs) (next bs)) :
    Returned c i m tail reject ret pc a (stageGas pc reject s l a more) (s.eval a >>= next) := by
  rw [stageCost ok]
  have h := stageRuns (i:=i) (m:=m) (tail:=ret::tail) ok count words (by simp;omega)
  cases he : s.eval a with
  | none => rw [he] at h; exact h
  | some bs =>
    rw [he] at h
    exact (cont bs (stageCount he) h.1).before h.2

end FormalEVM.IR.Checked.Pipeline

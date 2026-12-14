import FormalEVM.IR.Checked.Pipeline
import FormalEVM.DSL.Source.CheckedUpdate

/-! Multi-result variant of the pipeline linker. This block falls through
    to the selected continuation with every output on the stack, or sends
    all arithmetic failures to the common reject PC. -/
namespace FormalEVM.IR.Checked.Pipeline.Outputs
open EVM
open DSL.Checked (Stage Expr Update)

def chain (c : Bytes) (reject : Nat) (es : List Expr) (final : List Step) :
    Nat → Nat → List Stage → List Link → Bool
  | pc, n, [], [] =>
    decide (n ≤ 16 ∧ reject ∈ jumpdests c) && label c pc &&
    Cursor.check c reject (pc+1) n (final.map Step.op) &&
    Batch.accepts es final (inputs n)
  | pc, n, s::ss, l::ls =>
    stageBlock c pc reject n s l && chain c reject es final l.dest (s.keep.length+1) ss ls
  | _, _, _, _ => false

def fee (reject : Nat) (final : List Step) :
    Nat → List Stage → List Link → List Nat → Nat
  | pc, s::ss, l::ls, a => stageGas pc reject s l a (fee reject final l.dest ss ls)
  | _, _, _, a => 1 + Ops.gas reject (final.map Step.op) a

def stop (reject : Nat) (final : List Step) : Nat → List Link → Nat
  | pc, [] => Ops.stop reject (pc+1) (final.map Step.op)
  | _, l::ls => stop reject final l.dest ls

theorem length {a ys : List Nat} {es : List Expr} {ss : List Stage}
    (ok : Update.run es ss a = some ys) : ys.length = es.length := by
  induction ss generalizing a with
  | nil => exact Batch.length ok
  | cons s ss ih =>
    rw [Update.run] at ok
    obtain ⟨_,_,t⟩ := Option.bind_eq_some_iff.mp ok
    exact ih t

theorem sound {c : Bytes} {i : Input} {m : Bytes} {a tail : List Nat}
    {reject arity pc : Nat} {es : List Expr} {final : List Step}
    {stages : List Stage} {links : List Link}
    (ok : chain c reject es final pc arity stages links = true)
    (count : a.length = arity) (words : Words a)
    (room : tail.length + 40 ≤ 1024) :
    Runs c i m tail reject pc a (stop reject final pc links)
      (fee reject final pc stages links a) (Update.run es stages a) := by
  induction stages generalizing links pc arity a with
  | nil =>
    cases links with
    | nil =>
      simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨⟨width,valid⟩,entry⟩,body⟩,shape⟩ := ok
      rw [← count] at body shape
      have first := label.path (i:=i) (xs:=a++tail) (m:=m) entry (by simp;omega)
      have final := Batch.path (i:=i) (m:=m) (tail:=tail) valid (by omega) words body shape
      simp only [Update.run,stop,fee]
      cases ev : DSL.Checked.gather a es <;> rw [ev] at final
      · obtain ⟨r,n,p⟩ := final
        exact ⟨r,n,first.trans p⟩
      · exact ⟨final.1,first.trans final.2⟩
    | cons => simp [chain] at ok
  | cons s ss ih =>
    cases links with
    | nil => simp [chain] at ok
    | cons l ls =>
      obtain ⟨part,rest⟩ := Bool.and_eq_true_iff.mp ok
      rw [Update.run,stop,fee,stageCost part]
      exact (stageRuns part count words room).thenRun fun _ h w => ih rest (stageCount h) w

end FormalEVM.IR.Checked.Pipeline.Outputs

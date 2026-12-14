import FormalEVM.IR.Checked.Pipeline.Stage

/-! A single arity-indexed chain of screened bytecode fragments. Each
    continuation may begin at any valid destination. The last one computes
    an arbitrary checked expression and returns to the original caller. -/
namespace FormalEVM.IR.Checked.Pipeline
open EVM
open DSL.Checked (Stage Expr)

structure Plan where
  links : List Link
  result : List Step

private def chain (c : Bytes) (reject : Nat) (e : Expr) (final : List Step) :
    Nat → Nat → List Stage → List Link → Bool
  | pc, n, [], [] => Checked.check c pc reject n e final
  | pc, n, s::ss, l::ls =>
    stageBlock c pc reject n s l && chain c reject e final l.dest (s.keep.length+1) ss ls
  | _, _, _, _ => false

private def fee (reject : Nat) (e : Expr) (final : List Step) :
    Nat → List Stage → List Link → List Nat → Nat
  | pc, s::ss, l::ls, a => stageGas pc reject s l a (fee reject e final l.dest ss ls)
  | _, _, _, a => Checked.gas reject e final a

def block (c : Bytes) (pc reject : Nat) (s : DSL.Checked.Pipeline) (p : Plan) : Bool :=
  decide (s.names.length ≤ 16) && chain c reject s.result p.result pc s.names.length s.stages p.links

def cost (pc reject : Nat) (s : DSL.Checked.Pipeline) (p : Plan) (a : List Nat) :=
  fee reject s.result p.result pc s.stages p.links a

variable {s : DSL.Checked.Pipeline} {plan : Plan} {c : Bytes} {i : Input}
  {m : Bytes} {a tail : List Nat} {reject ret pc : Nat}

private theorem inductionPath {e : Expr} {final : List Step} {arity : Nat}
    {stages : List Stage} {links : List Link}
    (ok : chain c reject e final pc arity stages links = true)
    (count : a.length = arity) (words : Words a)
    (target : ret ∈ jumpdests c) (room : tail.length + 41 ≤ 1024) :
    Returned c i m tail reject ret pc a (fee reject e final pc stages links a)
      (DSL.Checked.Pipeline.run e stages a) := by
  induction stages generalizing links pc arity a with
  | nil =>
    cases links with
    | nil => exact Checked.sound ok count words target (by omega)
    | cons => simp [chain] at ok
  | cons s ss ih =>
    cases links with
    | nil => simp [chain] at ok
    | cons l ls =>
      simp only [chain,Bool.and_eq_true] at ok
      simp only [fee,DSL.Checked.Pipeline.run]
      exact stageSound ok.1 count words room fun _ count' words' => ih ok.2 count' words'

theorem sound (ok : block c pc reject s plan = true)
    (count : a.length = s.names.length) (words : Words a)
    (target : ret ∈ jumpdests c) (room : tail.length + 41 ≤ 1024) :
    Returned c i m tail reject ret pc a (cost pc reject s plan a) (s.eval a) :=
  inductionPath (Bool.and_eq_true_iff.mp ok).2 count words target room

open World World.Execution

theorem execute {m : EVM.Bytes} {p : Process} (ok : block (image p) pc reject s plan = true)
    (cpu : p.cpu = ⟨pc,a++ret::tail,m⟩) (count : a.length = s.names.length) (words : Words a)
    (deny : Gate.Deny (image p) reject) (target : ret ∈ jumpdests (image p))
    (room : tail.length + 41 ≤ 1024) (j : State) :
    Execution.eval j p = dispatch j p ret tail (cost pc reject s plan a) (s.eval a) :=
  (sound ok count words target room).eval cpu deny j

end FormalEVM.IR.Checked.Pipeline

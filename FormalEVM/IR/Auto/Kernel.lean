import FormalEVM.IR.Checked.Return
import FormalEVM.World.Gate

/-! An internal call is summarized only by a proof over the same linked bytes.
The dynamic result PC, arguments and untouched suffix of the stack are checked
at each use. No assumption about the target code is added to the caller. -/
namespace FormalEVM.IR.Auto.FrameProof
open EVM World.Execution
set_option maxHeartbeats 1200000

/-- An unknown cost still supports unbounded execution, but can never
authorize a fixed funding schedule. -/
def KernelBudget (bound : Option Nat) (paid : Nat) : Prop :=
  ∀ n, bound = some n → paid ≤ n

theorem KernelBudget.unknown {paid : Nat} : KernelBudget none paid := by
  intro n h
  contradiction

theorem KernelBudget.known {paid n : Nat} (h : paid ≤ n) : KernelBudget (some n) paid := by
  intro cap eq
  exact Option.some.inj eq ▸ h

structure Kernel where
  code : Bytes
  pc : Nat
  reject : Nat
  arity : Nat
  reserve : Nat
  apply : List Nat → Option Nat
  accepts : List Nat → Prop := fun _ => True
  limit : Option Nat := none
  certified : ∀ {i : Input} {m : Bytes} {tail : List Nat} {ret : Nat} {args : List Nat},
    ret ∈ jumpdests code → tail.length + reserve ≤ 1024 →
    args.length = arity → Checked.Words args → accepts args →
    ∃ paid, KernelBudget limit paid ∧ Checked.Returned code i m tail reject ret pc args paid (apply args)

instance : Repr Kernel where
  reprPrec k _ := "kernel@" ++ repr k.pc

def Kernel.check (k : Kernel) (c : Bytes) (labels : List Nat) (pc ret : Nat) :=
  decide (pc = k.pc) && decide (ret ∈ labels) &&
  Region.sees c k.reject [.op 91,.op 95,.op 95,.op 253] && decide (c = k.code)

/-- Both exits are checked. On success the subroutine proof supplies a word
bound for the continuation even when the arithmetic model uses unbounded Nat. -/
def Kernel.eval (k : Kernel) (ret : Nat) (xs : List Nat) (bad : Prop) (next : List Nat → Prop) :=
  let args := xs.take k.arity
  let tail := xs.drop (k.arity + 1)
  xs = args ++ ret::tail ∧ args.length = k.arity ∧ Checked.Words args ∧ k.accepts args ∧
  tail.length + k.reserve ≤ 1024 ∧
  (k.apply args = none → bad) ∧
  ∀ x, k.apply args = some x → x < modulus → next (x::tail)

theorem Kernel.resumePriced {k : Kernel} {c : Bytes} {pc ret : Nat} {xs : List Nat}
    {P bad : Prop} {next : List Nat → Prop} (i : Input) (m : Bytes)
    (ok : k.check c (jumpdests c) pc ret = true)
    (model : k.eval ret xs bad next)
    (failed : ∀ {paid ys}, KernelBudget k.limit paid → Path c i ⟨pc,xs,m⟩ paid ⟨k.reject,ys,m⟩ →
      Gate.Deny c k.reject → ys.length ≤ 1022 → bad → P)
    (success : ∀ {paid ys}, KernelBudget k.limit paid → Path c i ⟨pc,xs,m⟩ paid ⟨ret,ys,m⟩ → next ys → P) : P := by
  simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
  obtain ⟨⟨⟨rfl,valid⟩,deny⟩,rfl⟩ := ok
  obtain ⟨stack,arity,words,allowed,room,onFail,onValue⟩ := model
  obtain ⟨paid,fit,path⟩ := k.certified (i := i) (m := m) valid room arity words allowed
  cases h : k.apply (xs.take k.arity) with
  | none =>
    rw [h] at path
    obtain ⟨ys,limit,p⟩ := path
    exact failed fit (by rw [stack]; exact p) ⟨deny.1,deny.2.1,deny.2.2.1,deny.2.2.2⟩ limit (onFail h)
  | some x =>
    rw [h] at path
    have step := path.2
    rw [← stack] at step
    exact success fit step (onValue x h path.1)

theorem Kernel.resume {k : Kernel} {c : Bytes} {pc ret : Nat} {xs : List Nat}
    {P bad : Prop} {next : List Nat → Prop} (i : Input) (m : Bytes)
    (ok : k.check c (jumpdests c) pc ret = true)
    (model : k.eval ret xs bad next)
    (failed : ∀ {paid ys}, Path c i ⟨pc,xs,m⟩ paid ⟨k.reject,ys,m⟩ →
      Gate.Deny c k.reject → ys.length ≤ 1022 → bad → P)
    (success : ∀ {paid ys}, Path c i ⟨pc,xs,m⟩ paid ⟨ret,ys,m⟩ → next ys → P) : P :=
  resumePriced i m ok model (fun _ => failed) (fun _ => success)

end FormalEVM.IR.Auto.FrameProof

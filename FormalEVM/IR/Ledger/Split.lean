import FormalEVM.IR.Ledger.Debit
import FormalEVM.IR.Ledger.Allocate
import FormalEVM.IR.Ledger.Emit

namespace FormalEVM.IR.Ledger.Split
open EVM Region DSL.Ledger
open Token (arg)
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

def check (c : Bytes) (pc : Nat) (f : Portion) :=
  let q := Portions.after (pc+20) f
  Debit.check c pc && Portions.check c (pc+20) f && Allocate.check c q &&
    Emit.check c (q+28) && decide (1 + Portions.peak f ≤ 1024 ∧ Portions.fee f ≤ 1024)

def commit (st : Storage.State) (e : Storage.Env) (i : Input) (cut : Nat) :=
  Emit.logs (Allocate.paid st e i cut) e i cut (arg i 68-cut)

/-- Two exact logs and all three storage writes, including the warm set and
    transaction-relative refund. The events are not collapsed on equal keys. -/
inductive Realization (c : Bytes) (live : LP.Scope) (e : Storage.Env) (i : Input)
    (f : Portion) (st : Storage.State) (s : DSL.State) : DSL.Outcome × DSL.State → Prop
  | success {t : DSL.State} (valid : DSL.LP.Valid t)
      (rep : LP.Represents live (commit st e i (f.value (arg i 68))) t)
      (done : Finished c i e st 80000 false (write 32 1) (commit st e i (f.value (arg i 68)))) :
      Realization c live e i f st s
        (Distribute.success e.caller (arg i 4) (arg i 36) (arg i 68) (f.value (arg i 68)),t)
  | failure (done : Finished c i e st 80000 true [] st) :
      Realization c live e i f st s (DSL.LP.failed .empty s)
  | staticViolation (ro : e.static = true)
      (done : ∀ gas, Storage.drive c i e st (gas+1) gas {} st = (.exception,st)) :
      Realization c live e i f st s (DSL.LP.failed .staticViolation s)

theorem realize {c : Bytes} {i : Input} {e : Storage.Env} {st : Storage.State} {g pc : Nat}
    {live : LP.Scope} {s : DSL.State} {f : Portion}
    (code : check c pc f = true) (rej : reject c 9 = true) (emit : logTrue c 266 = true)
    (safe : f.safe g = true) (issue : DSL.LP.supply s = g)
    (sender : e.caller < 2^160) (ha : arg i 4 < 2^160) (hb : arg i 36 < 2^160)
    (v : DSL.LP.Valid s) (rep : LP.Represents live st s)
    (entry : Reached c i e st 512 ⟨pc,[],[]⟩ st) :
    Realization c live e i f st s
      (Distribute.effect s e.caller (arg i 4) (arg i 36) (arg i 68) e.static f) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at code
  obtain ⟨⟨⟨⟨debit,portion⟩,alloc⟩,events⟩,room,budget⟩ := code
  have word : st.current (LP.units e.caller) < modulus := by
    rw [rep.funds _ sender]
    exact v.balance _
  generalize eq : arg i 68 = n
  have start := Debit.path debit rej sender word entry eq
  unfold Debit.result at start
  rw [rep.funds _ sender] at start
  unfold Distribute.effect
  by_cases bad : n > DSL.LP.balance s e.caller
  · simp only [bad,ite_true] at start ⊢
    exact .failure start
  simp only [bad,ite_false] at start ⊢
  cases rw : e.static with
  | true => exact .staticViolation rw (by simpa [rw] using start)
  | false =>
    simp only [rw,Bool.false_eq_true,ite_false] at start
    subst n
    have funds := Nat.le_of_not_gt bad
    have amount : arg i 68 ≤ g := issue ▸ Nat.le_trans funds (v.issued.bound _)
    have paid := Portions.path safe portion amount (tail := [arg i 68]) room start
    have small := Portion.bound safe (arg i 68)
    obtain ⟨allocation,next⟩ := Allocate.path alloc rw sender ha hb rep v funds small paid
    exact .success (Distribute.valid v funds small) (next.same rfl)
      (Emit.path events rw emit (by omega) allocation)

end FormalEVM.IR.Ledger.Split

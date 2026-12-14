import FormalEVM.LP.Move
import FormalEVM.IR.WordReturn

namespace FormalEVM.LP
open EVM IR
open Token (arg)
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

theorem approvalTopic : read 32 (code.drop 293) = topic "Approval" := by decide +kernel
theorem transferTopic : read 32 (code.drop 443) = topic "Transfer" := by decide +kernel

theorem emitValid : IR.logTrue code 475 = true := by decide +kernel

variable {live : Scope} {i : Input} {e : Storage.Env} {st : Storage.State} {s : DSL.State}

theorem approve (ok : Decodes .approve i) (v : DSL.LP.Valid s) (rep : Represents live st s)
    (sep : Separate live) (pair : live e.caller (arg i 4)) :
    Realizes live e i .approve st s (DSL.LP.approveResult s e.caller (arg i 4) (arg i 36) e.static) := by
  let a := e.caller
  let b := arg i 4
  let n := arg i 36
  let k := limit a b
  have q : Reached code i e st (119+93) ⟨289,[k,n,n,a,b],write 32 a ++ write 32 b⟩ st :=
    (beginCall ok e st).fixed (Paths.setLimit i e st b)
  unfold DSL.LP.approveResult
  cases ro : e.static with
  | true => exact .staticViolation ro (q.staticWrite rfl ro)
  | false =>
    have fits : n < 2^256 := read_lt 32 _
    have h := rep.approve sep pair e n
    refine .success (by decide) (v.approve a b fits) (h.same rfl) (.event (by decide)) ?_
    have put := q.store rfl ro (by simp)
    have done := put.fixed (Paths.approved i e (st.store e k n) n a b a b)
    rw [approvalTopic] at done
    exact done.logTrue emitValid ro (by decide)

private theorem plainLog {cap a b n : Nat} {t : Storage.State}
    (q : Reached code i e st cap ⟨475,[topic "Transfer",a,b],write 32 n⟩ t)
    (rw : e.static = false) (room : cap + 1775 ≤ reserve) :
    Finished code i e st reserve false (write 32 1) (logged t e "Transfer" a b n) := by
  apply Reached.logTrue (n := n) (tail := []) _ emitValid rw room
  rw [List.append_nil]
  exact q

theorem transfer (ok : Decodes .transfer i) (v : DSL.LP.Valid s) (rep : Represents live st s)
    (caller : e.caller < 2^160) :
    Realizes live e i .transfer st s (DSL.LP.sendResult s e.caller (arg i 4) (arg i 36) e.static) := by
  let a := e.caller
  let b := arg i 4
  let n := arg i 36
  have hb : b < 2^160 := ok.first (by simp)
  have start : Reached code i e st 136 ⟨404,[n,a,b,0],[]⟩ st :=
    ((beginCall ok e st).fixed (Paths.sendArgs i e st b)).relax (by decide)
  change Reached code i e st 136 ⟨404,[arg i 36,a,b,0],[]⟩ st at start
  clear n
  generalize hn : arg i 36 = n at start ⊢
  have exec := move start rep v caller hb
  unfold DSL.LP.sendResult
  by_cases short : n > DSL.LP.balance s a
  · rw [ite_eq_left short] at exec ⊢
    exact .failure exec
  rw [ite_eq_right short] at exec ⊢
  cases ro : e.static with
  | true =>
    rw [ro] at exec
    exact .staticViolation ro exec
  | false =>
    simp only [ro,Bool.false_eq_true,↓reduceIte] at exec
    subst n
    let n := arg i 36
    have after := rep.move caller hb e n
    refine .success (by decide) (v.transfer b (Nat.le_of_not_gt short))
      (after.same rfl) (.event (by decide)) ?_
    have pay := exec.fixed (Paths.paid i e (moved st e a b n) a b n)
    rw [transferTopic] at pay
    exact plainLog pay ro (by decide)

end FormalEVM.LP

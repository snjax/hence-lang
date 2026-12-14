import FormalEVM.LP.Move
import FormalEVM.IR.WordReturn

namespace FormalEVM.LP
open EVM IR
open Token (arg)
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

variable {origin : Frame} {c : Bytes} (r : Fragment c) {live : Scope} {i : Input} {e : Storage.Env} {st : Storage.State} {s : DSL.State}

theorem approve (entry : ReachedFrom origin c i e st 512 ⟨r.spender,[arg i 4],[]⟩ st) (v : DSL.LP.Valid s) (rep : Represents live st s)
    (sep : Separate live) (pair : live e.caller (arg i 4)) :
    RealizationFrom origin c live e i .approve st s (DSL.LP.approveResult s e.caller (arg i 4) (arg i 36) e.static) := by
  let a := e.caller
  let b := arg i 4
  let n := arg i 36
  let k := limit a b
  have q : ReachedFrom origin c i e st (512+93) ⟨r.approveWrite,[k,n,n,a,b],write 32 a ++ write 32 b⟩ st :=
    entry.fixed (r.setLimit i e st b)
  unfold DSL.LP.approveResult
  cases ro : e.static with
  | true => exact .staticViolation ro (q.staticWrite r.approveWriteOp ro)
  | false =>
    have fits : n < 2^256 := read_lt 32 _
    have h := rep.approve sep pair e n
    refine .success (by decide) (v.approve a b fits) (h.same rfl) (.event (by decide)) ?_
    have put := q.store r.approveWriteOp ro (by simp)
    have done := put.fixed (r.approved i e (st.store e k n) n a b a b)
    rw [r.approvalTopic] at done
    exact done.logTrue r.emitValid ro (by decide)

theorem plainLog (r : Shared c) {cap a b n : Nat} {t : Storage.State}
    (q : ReachedFrom origin c i e st cap ⟨r.log,[topic "Transfer",a,b],write 32 n⟩ t)
    (rw : e.static = false) (room : cap + 1775 ≤ reserve) :
    FinishedFrom origin c i e st reserve false (write 32 1) (logged t e "Transfer" a b n) := by
  apply ReachedFrom.logTrue (n := n) (tail := []) _ r.emitValid rw room
  rw [List.append_nil]
  exact q

theorem transferClean (r : Shared c) (entry : ReachedFrom origin c i e st 512 ⟨r.receiver,[arg i 4,0],[]⟩ st)
    (first : arg i 4 < 2^160) (v : DSL.LP.Valid s) (rep : Represents live st s)
    (caller : e.caller < 2^160) :
    RealizationFrom origin c live e i .transfer st s (DSL.LP.sendResult s e.caller (arg i 4) (arg i 36) e.static) := by
  let a := e.caller
  let b := arg i 4
  let n := arg i 36
  have hb : b < 2^160 := first
  have start : ReachedFrom origin c i e st 529 ⟨r.movePC,[n,a,b,0],[]⟩ st :=
    (entry.fixed (r.sendArgs i e st b)).relax (by decide)
  change ReachedFrom origin c i e st 529 ⟨r.movePC,[arg i 36,a,b,0],[]⟩ st at start
  clear n
  generalize hn : arg i 36 = n at start ⊢
  have exec := move r start rep v caller hb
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
    have pay := exec.fixed (r.paid i e (moved st e a b n) a b n)
    rw [r.transferTopic] at pay
    exact plainLog r pay ro (by decide)

theorem transfer (r : Shared c) (entry : ReachedFrom origin c i e st 512 ⟨r.receiver,[arg i 4,0],[]⟩ st)
    (ok : Decodes .transfer i) (v : DSL.LP.Valid s) (rep : Represents live st s)
    (caller : e.caller < 2^160) :
    RealizationFrom origin c live e i .transfer st s (DSL.LP.sendResult s e.caller (arg i 4) (arg i 36) e.static) :=
  transferClean r entry (ok.first (by simp)) v rep caller

end FormalEVM.LP

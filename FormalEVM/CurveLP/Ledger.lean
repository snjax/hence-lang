import FormalEVM.CurveLP.LedgerEntry
import FormalEVM.CurveLP.Meaning
import FormalEVM.LP.Write
import FormalEVM.LP.Views

namespace FormalEVM.CurveLP
open EVM IR DSL.CurveLP
open Token (arg)
set_option maxHeartbeats 900000
set_option maxRecDepth 14000

variable {live : LP.Scope} {i : Input} {e : Storage.Env} {st : Storage.State} {s : DSL.State}

theorem totalSupply (ok : LP.Decodes .totalSupply i) (v : Valid s) (rep : Represents live st s) :
    Realizes live e i false st s (⟨.success (DSL.LP.supply s),[]⟩,s) :=
  Realizes.read (LP.totalSupply fragment (beginCall ok e st) v.lp rep.ledger) v rep rfl

theorem balanceOf (ok : LP.Decodes .balanceOf i) (v : Valid s) (rep : Represents live st s) :
    Realizes live e i false st s (⟨.success (DSL.LP.balance s (arg i 4)),[]⟩,s) :=
  Realizes.read (LP.balanceOf fragment (beginCall ok e st) ok v.lp rep.ledger) v rep rfl

theorem allowance (ok : LP.Decodes .allowance i) (v : Valid s) (rep : Represents live st s)
    (pair : live (arg i 4) (arg i 36)) :
    Realizes live e i false st s (⟨.success (DSL.LP.allowance s (arg i 4) (arg i 36)),[]⟩,s) :=
  Realizes.read (LP.allowance fragment (beginCall ok e st) v.lp rep.ledger pair) v rep rfl

theorem transfer (ok : LP.Decodes .transfer i) (v : Valid s) (rep : Represents live st s)
    (caller : e.caller < 2^160) :
    Realizes live e i false st s (DSL.LP.sendResult s e.caller (arg i 4) (arg i 36) e.static) := by
  have exec := LP.transfer fragment (beginCall ok e st) ok v.lp rep.ledger caller
  unfold DSL.LP.sendResult at exec ⊢
  split at exec
  · rename_i lack
    rw [ite_eq_left lack]
    cases exec with | failure done => exact .failure done
  · rename_i enough
    rw [ite_eq_right enough]
    split at exec
    · rename_i ro
      rw [ite_eq_left ro]
      cases exec with | staticViolation _ done => exact .staticViolation ro done
    · rename_i rw
      simp only [ite_eq_right rw]
      cases exec with
      | success fits _ _ logs done =>
        have moved := rep.move caller (ok.first (by simp)) e (arg i 36)
        exact .success fits (v.transfer _ (Nat.le_of_not_gt enough))
          (moved.same (r := LP.commit st e i .transfer) rfl) logs done

theorem approve (ok : LP.Decodes .approve i) (v : Valid s) (rep : Represents live st s)
    (sep : LP.Separate live) (pair : live e.caller (arg i 4)) :
    Realizes live e i false st s (approveResult s e.caller (arg i 4) (arg i 36) e.static) := by
  let a := e.caller
  let b := arg i 4
  let n := arg i 36
  let k := LP.limit a b
  have q : Reached code i e st (512+96)
      ⟨388,[k,k,n,n,a,b],write 32 a ++ write 32 b⟩ st :=
    (beginCall ok e st).fixed (Paths.setLimit i e st b)
  have p := (q.load (by decide +kernel) (by simp)).fixed (Paths.reset i e (st.touch k)
    (st.current k) k n a b)
  have guard : (flag (n = 0) ||| flag (st.current k = 0)) = 0 ↔
      n ≠ 0 ∧ DSL.LP.allowance s a b ≠ 0 := by
    rw [Nat.or_eq_zero_iff,Proof.flag_zero,Proof.flag_zero,
      show st.current k = _ from rep.ledger.limits a b pair]
  simp only [guard] at p
  unfold approveResult
  by_cases invalid : n ≠ 0 ∧ DSL.LP.allowance s a b ≠ 0
  · rw [ite_eq_left invalid] at p ⊢
    exact .failure (p.abort rejectValid (by simp) (by decide))
  rw [ite_eq_right invalid] at p ⊢
  unfold DSL.LP.approveResult
  cases ro : e.static with
  | true => exact .staticViolation ro (p.staticWrite fragment.approveWriteOp ro)
  | false =>
    have fits : n < 2^256 := read_lt 32 _
    have h := (rep.same (r := st.touch k) rfl).approve sep pair e n
    refine .success (final := LP.logged ((st.touch k).store e k n) e "Approval" a b n)
      (by decide) (v.approve a b fits) (h.same rfl) (.event (by decide)) ?_
    have put := p.store fragment.approveWriteOp ro (by simp)
    have done := put.fixed (fragment.approved i e ((st.touch k).store e k n) n a b a b)
    rw [fragment.approvalTopic] at done
    exact done.logTrue fragment.emitValid ro (by decide)

end FormalEVM.CurveLP

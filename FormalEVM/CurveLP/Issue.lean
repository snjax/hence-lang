import FormalEVM.IR.Auto.Stitch
import FormalEVM.CurveLP.IssueBlocks
import FormalEVM.CurveLP.Ledger
import FormalEVM.CurveLP.Resize
import FormalEVM.DSL.CurveLP.Issue

namespace FormalEVM.CurveLP
open EVM DSL.CurveLP IR
open Token (arg)
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

private theorem touched (t : Storage.State) (k : Nat) :
    (t.touch k).current = t.current := rfl

private theorem wrap {x y : Nat} (hx : x < modulus) (hy : y < modulus) :
    (x+y)%modulus < y ↔ modulus ≤ y+x := by unfold modulus at *; omega

private theorem addressWord (a : Nat) : a >>> 160 = 0 ↔ a < 2^160 := by
  rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff]; simp

private theorem minus {x y : Nat} (hx : x < 2^256) (hy : y ≤ x) :
    (x + 2^256 - y) % 2^256 = x - y := LP.subWord hx hy

-- Both directions use the same block index, branch solver, event and
-- arithmetic normalization. No path or gas expression is supplied here.
local macro "replay_resize " m:term:max spec:ident stable:ident physical:ident : tactic =>
  `(tactic| (
    intro i e st live s ok v rep
    have h := ReachedFrom.start (enter ok e st) (by decide +kernel : price $m ≤ 512)
    have n : read 32 (i.data.drop 36) < modulus := read_lt 32 _
    have bound : DSL.LP.balance s (read 32 (i.data.drop 4)) ≤ DSL.LP.supply s := v.lp.issued.bound _
    have topic := fragment.transferTopic
    dsimp only [fragment] at topic
    have fits := v.lp.fits
    unfold $spec:ident arg
    by_cases a : read 32 (i.data.drop 4) < 2^160
    case neg =>
      rw [ite_eq_right a]
      stitch_storage h using [FormalEVM.CurveLP.IssueBlocks] branching
      all_goals
        first
        | exact .failure (h.abort rejectValid (by simp) (by decide))
        | simp only [Nat.or_eq_zero_iff,addressWord,a,and_false] at *
    rw [ite_eq_left a]
    stitch_storage h using [FormalEVM.CurveLP.IssueBlocks,FormalEVM.CurveLP.Segments] until [LP.Shared.log fragment, LP.Shared.reject fragment]
    all_goals
      simp only [(addressWord _).mpr a, Nat.or_zero, Proof.flag_zero, Proof.xor_zero,
        rep.info.owner, touched, LP.unitKey a, rep.ledger.total, rep.ledger.funds _ a,
        wrap n v.lp.fits, topic] at *
      unfold modulus at *
      first
      | rw [ite_eq_left (by omega)]; exact .failure (h.abort rejectValid (by simp) (by decide))
      | rw [ite_eq_right (by omega)]
        first | exact .staticViolation (by assumption) h | skip
    all_goals
      simp only [Bool.false_eq_true,↓reduceIte]
      have done := LP.plainLog fragment h (by assumption) (by decide)
      refine .success (by decide) ?_ ?_ ?_ done
      · apply $stable v; omega
      · apply ($physical rep e a _).same
        simp only [LP.logged, increased, decreased, LP.credited, LP.debited,
          Storage.State.store_other _ _ (notSupply _),
          Storage.State.store_other _ _ (Ne.symm (notSupply _)),
          touched, rep.ledger.total, rep.ledger.funds _ a]
        first
        | simp (disch := omega) only [minus]
        | simp (disch := omega) only [Nat.mod_eq_of_lt, Nat.add_comm]
      · exact .event (by decide)))

theorem mint : ∀ {i : Input} {e : Storage.Env} {st : Storage.State} {live : LP.Scope} {s : DSL.State},
    Accepts .mint i → Valid s → Represents live st s →
    Realizes live e i false st s
      (if arg i 4 < 2^160 then mintResult s e.caller (arg i 4) (arg i 36) e.static
       else DSL.LP.failed .empty s) := by
  replay_resize .mint mintResult Valid.mint Represents.increase

theorem burnFrom : ∀ {i : Input} {e : Storage.Env} {st : Storage.State} {live : LP.Scope} {s : DSL.State},
    Accepts .burnFrom i → Valid s → Represents live st s →
    Realizes live e i false st s
      (if arg i 4 < 2^160 then burnResult s e.caller (arg i 4) (arg i 36) e.static
       else DSL.LP.failed .empty s) := by
  replay_resize .burnFrom burnResult Valid.burn Represents.decrease

end FormalEVM.CurveLP

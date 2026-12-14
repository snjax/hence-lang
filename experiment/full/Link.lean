import full.Artifact
import full.Acceptance
import full.Quote
import full.Dispatch

namespace Proof.Curve
open Curve3Pool
set_option maxHeartbeats 5000000
set_option maxRecDepth 60000

-- Between the guard and RETURN we execute the actual Vyper epilogue,
-- restoration loop and fee calculation. Gas is assumed sufficient.
def continueQuote (e : AMM.Frame) (m s : AMM.Store) (stack : List Nat) : AMM.Result :=
  match Guard.exec m Artifact.fragment stack with
  | .ok t => Return.epilogue e m s t
  | .revert => .revert
  | .invalid => .unsupported

structure QuoteFrame (p : Pool) (q : Request) (d v : Nat)
    (e : AMM.Frame) (m b s : AMM.Store) : Prop where
  solver : FrameAt m (order p q) d v
  address : m 512 = 7694
  index : e.d.load 36 = q.j.val
  rate : b (320+32*q.j.val) = 10^18 * unit q.j
  reserve : b (416+32*q.j.val) = normalized p q.j
  fee : s 2 = q.fee

theorem quotePath (p : Pool) (q : Request) (d v : Nat)
    (e : AMM.Frame) (m b s : AMM.Store) (tail : List Nat)
    (state : QuoteFrame p q d v e m b s) (ne : q.i ≠ q.j)
    (le : v+1 ≤ normalized p q.j) (fee : q.fee ≤ _root_.Curve.feeBase) :
    let r := continueQuote e m s (Return.saved b tail)
    let u := pack (order p q) d v
    (Guard.valid u ∧ ∃ n, r = .ok s [n] [] ∧ quote p q n) ∨
    (Guard.valid u = false ∧ r = .revert) := by
  have h := (Artifact.executed m (Return.saved b tail)).1
  have read := extract (o := order p q) ne state.solver
  rw [read] at h
  dsimp only [continueQuote]
  rw [h]
  by_cases ok : Guard.valid (pack (order p q) d v) = true
  · rw [ite_eq_left ok]
    have guard := ok
    simp only [Guard.valid,Bool.and_eq_true] at guard
    obtain ⟨⟨bound,pre⟩,post⟩ := guard
    obtain ⟨_,_,_,_,_,small,_,positive⟩ := of_decide_eq_true bound
    have priceOk : price p q d v (normalized p q.j-v-1) :=
      ⟨ne,positive,certified positive pre,certified positive post,by omega⟩
    have hu : 0 < unit q.j := by unfold unit; split <;> decide
    have val := Return.finish e s b m tail q.j state.address state.index state.rate
      (by rw [state.solver.virtual,state.reserve]; exact le)
      (by rw [state.reserve]; exact small) (by rw [state.fee]; exact fee)
    rw [state.reserve,state.solver.virtual,state.fee] at val
    exact .inl ⟨ok,_,val,_,_,_,priceOk,(_root_.Curve.quote_correct _ _ _ hu fee).2.2⟩
  · rw [ite_eq_right ok]
    exact .inr ⟨by simpa using ok,rfl⟩

theorem guaranteed (m : AMM.Store) (stack : List Nat) :
    let u := Guard.read m
    Guard.bounded u → inner u.a u.x u.y u.z u.d → inner u.a u.w u.v u.z u.d →
    Guard.exec m Artifact.fragment stack = .ok stack := by
  intro u b pre post
  rw [(Artifact.executed m stack).1,ite_eq_left (noFalseReject b pre post)]
end Proof.Curve

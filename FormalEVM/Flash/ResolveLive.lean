import FormalEVM.Flash.Resolution
import FormalEVM.Proof.Fees

namespace FormalEVM.Flash.Loan
open World World.Execution
open EVM.Storage (Meter)
set_option maxRecDepth 12000
set_option maxHeartbeats 550000

variable {p : Process} {a n due b : Nat}

theorem settleBound (s : EVM.Storage.State) (e : EVM.Storage.Env) (n : Nat) :
    (meter s e n).Within 25894 := by
  have load : (Meter.fixed (loadCost s + 2)).Within 2138 := by
    have bound := EVM.Storage.readBound (s.warm 0)
    unfold Meter.Within Meter.fixed loadCost
    dsimp
    omega
  exact (load.seq (Meter.putWithin (s.touch 0) e 0 (s.current 0 + fee n))).seq
    (Meter.fixedWithin (15+1637+4))

theorem resolveLive (installed : image p = code) (cpu : p.cpu = ⟨382,[],mem n due b⟩)
    (rw : p.env.readOnly = false) (addr : arg (Pure.input p.env) 4 = a)
    (fits : due < EVM.modulus) (balance : b < EVM.modulus) (word : n < EVM.modulus)
    (paid : due ≤ b) (low : tally p + fee n < EVM.modulus) (funded : 26027 ≤ p.env.gas) :
    ∀ j, eval j p = some (outcome p j a n due b) := by
  let q := next p 27 ⟨392,[],mem n due b⟩ p.journal
  have check : Straight p 27 q := Straight.unchanged (by
    rw [cpu,installed]
    have op := Block.solvent (Pure.input p.env) (context p.journal p.env)
      (project p.journal p.env.owner) b (fee n) n due fits balance
    rw [ite_eq_right (Nat.not_lt_of_ge paid)] at op
    exact op)
  have path := check.path (by omega)
  have bound := settleBound (project q.journal q.env.owner) (context q.journal q.env) n
  have active : 26000 ≤ q.env.gas := by change 26000 ≤ p.env.gas-27; omega
  rcases releaseExact (p := q) (n := n) (due := due) (b := b) installed rw rfl addr word low
      with stop|success
  · unfold Meter.Within at bound
    have reasons := stop.2
    unfold price at reasons
    omega
  intro j
  rw [outcome,ite_eq_left paid]
  exact path j _ (success j)

end FormalEVM.Flash.Loan

import FormalEVM.Flash.Borrower
import FormalEVM.Flash.Resolution
import FormalEVM.Flash.LoanSpec

namespace FormalEVM.Flash.Loan
open World World.Execution World.Calls
open DSL.Examples.Token (bal)
set_option maxRecDepth 12000
set_option maxHeartbeats 500000

structure Receipt (k : Token.Scope) (s : DSL.State) (j : State) (f : Frame)
    (a : Address) (n : Nat) (u : DSL.State) (q : Process) (r : Outcome) : Prop where
  callsVerified : Reconciled k s j f a n u q
  exactResult : r = outcome q j a.val n (owed s n) (u (bal 256))
  dsl : ∀ z out t, DSL.Examples.Flash.admits "loan" (request z f.sender.val a.val n)
      (replies (s (bal 256)) (u (bal 256))) out t ↔
    out = (plan a.val n (s (bal 256)) (u (bal 256))).toOutcome ∧
      t = settled z n (s (bal 256)) (u (bal 256))
  funded : r.exit.success = true ↔ owed s n ≤ u (bal 256)
  success : r.exit.success = true →
    Asset k u r.pending ∧
    r.pending.ledger.state.current f.owner 0 = j.ledger.state.current f.owner 0 + fee n ∧
    phaseWord r.pending f = 0 ∧
    r.pending.ledger.state.logs = q.journal.ledger.state.logs ++ [event f.owner.val a.val n] ∧
    j.ledger.state.current f.owner 0 + fee n < EVM.modulus
  failure : r.exit.success = false →
    r.pending = j ∧ r.exit = .reverted (errorBytes (u (bal 256)) (owed s n))

variable {k : Token.Scope} {s u : DSL.State} {j : State} {f : Frame}
  {a : Address} {n : Nat} {p q : Process}

theorem confirmed (info : Reconciled k s j f a n u q) (sent : Funded k s j f a n p)
    (pool : f.owner.val = 256)
    (fit : owed s n ≤ u (bal 256) → tally q + fee n < EVM.modulus) :
    Receipt k s j f a n u q (outcome q j a.val n (owed s n) (u (bal 256))) := by
  have bound : u (bal 256) < EVM.modulus :=
    Nat.lt_of_le_of_lt info.asset.bound (by decide : DSL.Examples.Token.supply < EVM.modulus)
  refine ⟨info,rfl,specification f.sender.isLt a.isLt sent.positive sent.enough
    sent.representable bound,?_,?_,?_⟩
  · unfold outcome
    split <;> simp_all only [Exit.success, Bool.false_eq_true]
  · unfold outcome
    split
    next enough =>
      intro _
      obtain ⟨slot,logs,phase,installed,away⟩ := publish q a.val n
      have tallyEq : tally q = j.ledger.state.current f.owner 0 := by
        unfold tally
        rw [info.owner,info.fees]
      have other : (30 : Address) ≠ q.env.owner := by
        intro eq
        have same := congrArg Fin.val eq
        rw [info.owner,pool] at same
        contradiction
      rw [info.owner,tallyEq] at slot
      rw [info.owner] at logs
      unfold phaseWord at phase
      rw [info.owner] at phase
      refine ⟨info.asset.move installed (away _ other),slot,phase,logs,?_⟩
      rw [← tallyEq]
      exact fit enough
    · intro h
      contradiction
  · unfold outcome
    split
    · intro h
      contradiction
    · exact fun _ => ⟨rfl,rfl⟩

/-- A call either rolls back (including insufficient gas and fee-counter
    overflow), or follows the four DSL effects and settles against the actual
    post-callback balance, with the specified success or typed error. -/
theorem checked (native : precompile f.codeAt = false) (installed : j.ledger.code f.codeAt = code)
    (ok : Allowed (phaseWord j f) f .loan)
    (pool : f.owner.val = 256) (asset : Asset k s j)
    (addr : arg (Pure.input f) 4 = a.val) (amount : arg (Pure.input f) 36 = n)
    (layout : Token.Move.Layout k 256 a.val)
    (supports : Supported k s j f a n) :
    V1.Abort (start j f) ∨ ∃ u q r, run j f = some r ∧ Receipt k s j f a n u q r := by
  have word : n < EVM.modulus := amount ▸ EVM.read_lt 32 _
  rcases fund installed ok pool asset addr amount layout with stop|⟨p,sent⟩
  · exact .inl stop
  rcases Loan.invoke sent word supports with stop|⟨r,u,done⟩
  · exact .inl stop
  rcases reconcile sent done with stop|⟨q,info⟩
  · exact .inl stop
  have bound : u (bal 256) < EVM.modulus :=
    Nat.lt_of_le_of_lt info.asset.bound (by decide : DSL.Examples.Token.supply < EVM.modulus)
  rcases resolve (p := q) (n := n) (b := u (bal 256)) (due := owed s n)
    info.installed info.cpu info.writable info.borrower sent.representable bound word
    with stop|⟨fit,receipt⟩
  · exact .inl (stop.prev info.path)
  exact .inr ⟨u,q,_,run_of_path native info.path (receipt j),confirmed info sent pool fit⟩

end FormalEVM.Flash.Loan

import FormalEVM.Exchange.AtCall
import FormalEVM.Token.BalanceCall

namespace FormalEVM.Exchange
open World World.Execution
open World.Calls (precompile)
open DSL.Exchange (Direction Exact)
open Token.Fixed (balanceBudget balancePrice)
set_option maxRecDepth 15000
set_option maxHeartbeats 140000
attribute [local irreducible] amount landing Token.balanceSlot EVM.keccak EVM.read
  Balance.entry Balance.child Balance.fee Balance.grant

variable {j : State} {f : Frame} {s : DSL.State} {d : Direction} {t : Exact}
  {p : Process} {token : Address}

theorem readCaps (p : Process) (token : Address) :
    balanceBudget p token (balancePrice p token) ≤ 4911 ∧
    Balance.fee p token + balancePrice p token ≤ 4875 := by
  have budgets := Token.Fixed.literalBudgets p token
  dsimp only at budgets
  split at budgets <;> split at budgets <;> simp only [Prod.mk.injEq] at budgets <;> omega

theorem decodeAmount {n : Nat} (fit : n < 2^256) :
    (Wire.decode .uint (.returned (EVM.write 32 n))).reply = .returned n := by
  have eq := Wire.decode_word (t := .uint) (n := n) (by decide) (by simp [DSL.Ty.fits,fit]) []
  rw [List.append_nil] at eq
  rw [eq]
  rfl

/-- The concrete quote, binding the observed token reserve to the DSL amount.
    The receipt gives the exact remaining gas and the entire observation list. -/
def Priced (j : State) (f : Frame) (s : DSL.State) (d : Direction) (t : Exact)
    (p : Process) (token : Address) (reserve : Nat) : Prop :=
  let price := DSL.Exchange.ordered d t (j.ledger.balance f.owner) reserve (amount f)
  let response := EVM.write 32 reserve
  let observed : List Observation := [⟨.staticCall,Balance.child p token,.returned response,
    Balance.grant p token - balancePrice p token⟩]
  let cost := Balance.fee p token + balancePrice p token + Answer.fee t (some price)
  Specifies j f s d t [.returned reserve]
    ⟨price,[DSL.Exchange.effect ((ambient j f).inject s) (.returned reserve)]⟩ ∧
  cost ≤ 5069 ∧ cost ≤ p.env.gas ∧
  ∃ a, run j f = some a ∧ a.pending.ledger = j.ledger ∧ a.observed = observed ∧
    a.gasLeft = p.env.gas - cost ∧ a.exit = Answer.discharge (some price)

theorem priced {reserve : Nat} {post : EVM.Storage.State}
    (call : AtCall j f s d t p token)
    (read : Token.Fixed.BalanceRead p token reserve (balancePrice p token)
      (balancePrice p token) post)
    (depth : p.journal.depth + 1 ≤ 1024) (gas : 5069 ≤ p.env.gas)
    (obs : p.observations = []) : Priced j f s d t p token reserve := by
  obtain ⟨budget,cap⟩ := readCaps p token
  obtain ⟨paid,enough⟩ := (Token.Fixed.balanceBudget_iff _ _ _).mp
    (Nat.le_trans budget (by omega : 4911 ≤ p.env.gas))
  have ran := read.paid enough
  unfold AtCall at call
  dsimp only at call
  rw [ite_eq_right (Nat.not_lt_of_ge paid),ite_eq_right (Nat.not_lt_of_ge depth),ran] at call
  obtain ⟨⟨spec,same,exec⟩,_⟩ := call
  let price := DSL.Exchange.ordered d t (j.ledger.balance f.owner) reserve (amount f)
  have answer : Answer.answer d t (j.ledger.balance f.owner) (amount f)
      (.returned (EVM.write 32 reserve)) = some price := by
    rw [Answer.answer,decodeAmount read.fits]
  simp only [expected,decodeAmount read.fits,answer,Answer.result,Option.getD_some] at spec
  dsimp only at exec
  rw [answer] at exec
  have fee := Answer.fee_bound t (some price)
  have bound : Balance.fee p token + balancePrice p token + Answer.fee t (some price) ≤ 5069 := by omega
  refine ⟨spec,bound,Nat.le_trans bound gas,_,exec,?_⟩
  have spend := Balance.exactGas ran [amount f,landing d t]
  dsimp only at spend
  rw [Nat.sub_sub_self enough] at spend
  simp only [Answer.settle,spend,ite_eq_right (show ¬ p.env.gas -
    (Balance.fee p token + balancePrice p token) < Answer.fee t (some price) by omega),
    close,Nat.sub_sub]
  rw [(Balance.observed ran _).1,obs]
  split <;> exact ⟨by first | exact same | rfl,rfl,rfl,rfl⟩

end FormalEVM.Exchange

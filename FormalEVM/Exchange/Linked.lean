import FormalEVM.Exchange.Certified
import FormalEVM.Exchange.Live

namespace FormalEVM.Exchange
open World World.Execution
open World.Calls (precompile)
open DSL.Exchange (Direction Exact)
set_option maxRecDepth 12000
set_option maxHeartbeats 100000
attribute [local irreducible] prepared amount landing preparationCost Balance.fee Balance.grant
  EVM.keccak EVM.read Token.balanceSlot AtCall Priced

variable {j : State} {f : Frame} {s asset : DSL.State} {d : Direction} {t : Exact}
  {p : Process} {token : Address}

private theorem link (same : p.journal.ledger = j.ledger) (owner : p.env.owner = f.owner)
    (codeAt : j.ledger.code token = Token.code) (ordinary : precompile token = false)
    (valid : DSL.Examples.Token.Reachable asset)
    (cell : (Token.Cell.balance f.owner.val).Matches (project j token) asset)
    (call : AtCall j f s d t p token) (depth : p.journal.depth + 1 ≤ 1024)
    (gas : 5069 ≤ p.env.gas) (obs : p.observations = []) :
    Token.Fixed.ReadsBalance DSL.Examples.Token p asset ∧
    Priced j f s d t p token (asset (.field "balance" f.owner.val)) := by
  have installed : p.journal.ledger.code token = Token.code := by rw [same,codeAt]
  have matchCell : (Token.Cell.balance p.env.owner.val).Matches (project p.journal token) asset := by
    unfold Token.Cell.Matches
    simp only [owner,project,same]
    exact cell
  obtain ⟨spec,read⟩ := Token.Fixed.literalBalanceOf installed ordinary valid matchCell
  have eq := priced call read depth gas obs
  unfold Token.Fixed.balance at eq
  rw [owner] at eq
  exact ⟨spec,eq⟩

/-- A nonzero ABI quote linked to the literal ERC-20 implementation.
    This bound includes both cold storage reads, a cold address, the
    forwarding rule and the most expensive post-call arithmetic branch. -/
theorem linked {scope : LP.Scope}
    (native : precompile f.codeAt = false) (img : j.ledger.code f.codeAt = code)
    (eth : j.ledger.balance f.owner < EVM.modulus)
    (clean : DSL.Ambient.Clean s) (v : DSL.Exchange.Valid s)
    (rep : Represents scope (project j f.owner) s) (slot : DSL.Exchange.token s = token.val)
    (ok : Decodes (quoteMethod d t) (Pure.input f)) (pos : amount f ≠ 0)
    (codeAt : j.ledger.code token = Token.code) (ordinary : precompile token = false)
    (valid : DSL.Examples.Token.Reachable asset)
    (cell : (Token.Cell.balance f.owner.val).Matches (project j token) asset)
    (depth : j.depth + 1 ≤ 1024) (gas : 7484 ≤ f.gas) :
    let p := prepared j f (landing d t)
    Token.Fixed.ReadsBalance DSL.Examples.Token p asset ∧
    Priced j f s d t p token (asset (.field "balance" f.owner.val)) := by
  have b := preparationBound j f
  have call := live native img (rep.token.trans slot) ok eth clean v pos
  rw [Live,ite_eq_right (by omega)] at call
  obtain ⟨_,_,own,obs,remaining,level⟩ := preparedContext j f (landing d t)
  exact link (initialLedger j f (landing d t)) own codeAt ordinary valid cell call
    (by rw [level]; exact depth) (by rw [remaining]; omega) obs

end FormalEVM.Exchange

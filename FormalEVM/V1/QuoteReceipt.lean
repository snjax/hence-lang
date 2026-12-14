import FormalEVM.V1.QuoteEntry
import FormalEVM.V1.Custody
import FormalEVM.V1.View
import FormalEVM.V1.Reject

namespace FormalEVM.V1.Quote
open World World.Execution World.Calls DSL.Examples.V1

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

variable {j : State} {f : Frame} {s a b : DSL.State} {d : Direction} {buy : Bool}

def requestFor (f : Frame) (s : DSL.State) : DSL.Context :=
  {args := [arg (Pure.input f) 4,arg (Pure.input f) 36],sender := f.sender.val,read := s,
   static := f.readOnly}

theorem bounds (d : Direction) (h : Custody s a b) :
    s d.input ≤ 10^24 ∧ s d.output ≤ 10^24 := by
  cases d
  · exact ⟨h.bounds.1,h.bounds.2.1⟩
  · exact ⟨h.bounds.2.1,h.bounds.1⟩

theorem slot (d : Direction) (rep : StorageRep (project j f.owner) s) :
    j.ledger.state.current f.owner 0 = reserves d (s d.input) (s d.output) := by
  cases d <;> exact rep.reserves

theorem passes (d : Direction) (buy : Bool) (s : DSL.State) (owner : f.owner.val = 256) :
    (if buy then d.buyMethod else d.swapMethod).passes (requestFor f s) = true ↔
      Allowed f buy (s d.input) (s d.output) := by
  rw [Allowed,owner]
  cases buy
  · exact swap_pass d
  · exact buy_pass d

theorem prepareTrade (installed : j.ledger.code f.codeAt = code)
    (free : Free j f) (ok : Decodes (trade d buy) (Pure.input f))
    (rep : StorageRep (project j f.owner) s) (h : Custody s a b) :
    (cost j f d buy (s d.input) (s d.output) ≤ f.gas →
        Path (start j f) (priced j f d buy (s d.input) (s d.output))) ∧
    (f.gas < cost j f d buy (s d.input) (s d.output) →
        eval j (start j f) = some ⟨j,.exception,0,[]⟩) :=
  price installed free ok (slot d rep) (bounds d h).1 (bounds d h).2

theorem denied (native : precompile f.codeAt = false)
    (installed : j.ledger.code f.codeAt = code)
    (free : Free j f) (ok : Decodes (trade d buy) (Pure.input f))
    (rep : StorageRep (project j f.owner) s) (h : Custody s a b) (owner : f.owner.val = 256)
    (bad : ¬ Allowed f buy (s d.input) (s d.output)) :
    let fee := cost j f d buy (s d.input) (s d.output) + 5
    DSL.Examples.V1.admits (method (trade d buy)).name (requestFor f s) []
      {result := .failure .empty} s ∧
    run j f = (if f.gas < fee then some ⟨j,.exception,0,[]⟩
      else some ⟨j,.reverted [],f.gas-fee,[]⟩) := by
  refine ⟨?_,rejected native installed free ok (slot d rep) (bounds d h).1 (bounds d h).2 bad⟩
  rw [trade_name]
  rw [Allowed,owner] at bad
  cases buy
  · exact swap_reject d h.pool.valid.1 f.sender.isLt (EVM.read_lt 32 _) (EVM.read_lt 32 _) bad
  · exact buy_reject d h.pool.valid.1 f.sender.isLt (EVM.read_lt 32 _) (EVM.read_lt 32 _) bad

theorem readonly (native : precompile f.codeAt = false)
    (installed : j.ledger.code f.codeAt = code)
    (free : Free j f) (ok : Decodes (trade d buy) (Pure.input f))
    (rep : StorageRep (project j f.owner) s) (h : Custody s a b) (owner : f.owner.val = 256)
    (good : Allowed f buy (s d.input) (s d.output)) (ro : f.readOnly = true) :
    DSL.Examples.V1.admits (method (trade d buy)).name (requestFor f s) []
      {result := .failure .staticViolation} s ∧
    run j f = some ⟨j,.exception,0,[]⟩ := by
  constructor
  · rw [trade_name,requestFor,ro]
    rw [Allowed,owner] at good
    cases buy
    · exact swap_static d h.pool.valid.1 f.sender.isLt (EVM.read_lt 32 _) (EVM.read_lt 32 _) good
    · exact buy_static d h.pool.valid.1 f.sender.isLt (EVM.read_lt 32 _) (EVM.read_lt 32 _) good
  have lead := prepareTrade installed free ok rep h
  by_cases low : f.gas < cost j f d buy (s d.input) (s d.output)
  · rw [run,native]; exact lead.2 low
  let p := priced j f d buy (s d.input) (s d.output)
  have stop := step_tstore_static (p := p) (k := 0) (v := 1)
    (stack := [debit (s d.input) (s d.output) buy.toNat (arg (Pure.input f) 4),
       credit (s d.input) (s d.output) buy.toNat (arg (Pure.input f) 4),
       s d.input,s d.output,d.inAsset,buy.toNat]) (by
       rw [opcode,show image p = code from installed,show p.cpu = _ from priced_cpu j d good]
       rfl) (congrArg EVM.Frame.stack (priced_cpu j d good)) ro
  exact run_of_path native (lead.1 (Nat.le_of_not_gt low)) (halt stop j)

private theorem plain {out : DSL.Outcome} {nextState : DSL.State} {amount limit sender : Nat}
    (h : Custody s a b) (addr : sender < 2^160) (wire : amount < 2^256) (tol : limit < 2^256)
    (good : allowed 256 sender (s d.input) (s d.output) buy.toNat amount limit) :
    let dx := debit (s d.input) (s d.output) buy.toNat amount
    let dy := credit (s d.input) (s d.output) buy.toNat amount
    DSL.Examples.V1.admits (if buy then d.buy else d.swap) (request s sender amount limit) replies out nextState ↔
      out = (settledPlan d sender dx dy (if buy then dx else dy)).toOutcome ∧
      nextState = d.update s dx dy := by
  dsimp only
  cases buy
  · change (sender ≠ 256 ∧ 0 < s d.input ∧ 0 < limit ∧
      limit ≤ exactIn (s d.input) (s d.output) (amount)) at good
    obtain ⟨other,hx,positive,enough⟩ := good
    have hy : 0 < s d.output := by
      by_cases hz : s d.output = 0
      · simp [exactIn,hz] at enough
        omega
      · omega
    have fits := Nat.lt_of_lt_of_le (input_bound hx hy (amount)) (bounds d h).2
    simp only [debit,credit,Bool.toNat,Bool.false_eq_true,ite_false]
    exact DSL.Examples.V1.swap_iff d h.pool.valid.1 addr other wire tol positive hx hy (Nat.lt_trans fits (by decide : 10^24 < 2^256)) enough
  · change (sender ≠ 256 ∧ 0 < s d.input ∧ 0 < amount ∧
      amount < s d.output ∧
      exactOut (s d.input) (s d.output) (amount) ≤ limit) at good
    obtain ⟨other,hx,positive,hy,enough⟩ := good
    simp only [debit,credit,Bool.toNat,ite_true]
    exact DSL.Examples.V1.buy_iff d h.pool.valid.1 addr other wire tol positive hx hy enough

/-- For either pricing direction, the amounts placed on the stack at PC 602
    suffice to specify the entire DSL outcome after two successful calls. -/
theorem success_iff {out : DSL.Outcome} {nextState : DSL.State}
    (h : Custody s a b) (owner : f.owner.val = 256)
    (good : Allowed f buy (s d.input) (s d.output)) (rw : f.readOnly = false) :
    let amount := arg (Pure.input f) 4
    let dx := debit (s d.input) (s d.output) buy.toNat amount
    let dy := credit (s d.input) (s d.output) buy.toNat amount
    DSL.Examples.V1.admits (method (trade d buy)).name (requestFor f s) replies out nextState ↔
      out = (settledPlan d f.sender.val dx dy (if buy then dx else dy)).toOutcome ∧
      nextState = d.update s dx dy := by
  dsimp only
  rw [trade_name,requestFor,rw]
  rw [Allowed,owner] at good
  exact plain (d := d) (buy := buy) h f.sender.isLt (EVM.read_lt 32 _) (EVM.read_lt 32 _) good

end FormalEVM.V1.Quote

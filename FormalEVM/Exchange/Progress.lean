import FormalEVM.Exchange.Runtime
import FormalEVM.Exchange.Linked

namespace FormalEVM.Exchange
open World World.Execution
open DSL.Exchange (Direction Exact)
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
attribute [local irreducible] amount landing prepared preparationCost Balance.entry Balance.child
  method Token.arg EVM.read IR.StaticABI.Decodes EVM.keccak Token.balanceSlot

variable {scope : LP.Scope} {j : State} {f : Frame} {s : DSL.State} {d : Direction} {t : Exact}
  {p : Process} {token : Address} {a : Outcome} {ex : Exit}

private theorem Answered.same (ans : Answered j f s d t p ex) :
    ∃ a, run j f = some a ∧ a.pending.ledger = j.ledger := by
  refine ⟨_,ans.2.2,?_⟩
  unfold Answer.settle
  split
  · rfl
  · simp only [close]
    split
    · exact ans.2.1
    · rfl

def Missing (p : Process) (token : Address) : Prop :=
  Balance.fee p token ≤ p.env.gas ∧ p.journal.depth + 1 ≤ 1024 ∧
  run (Balance.entry p token) (Balance.child p token) = none

private theorem AtCall.same (call : AtCall j f s d t p token) :
    (run j f = none ∧ Missing p token) ∨
    ∃ a, run j f = some a ∧ a.pending.ledger = j.ledger := by
  unfold AtCall at call
  dsimp only at call
  split at call
  · exact .inr ⟨_,call,rfl⟩
  next paid =>
    split at call
    · exact .inr call.same
    next level =>
      cases h : run (Balance.entry p token) (Balance.child p token) with
      | none =>
        rw [h] at call
        exact .inl ⟨call,Nat.le_of_not_lt paid,Nat.le_of_not_lt level,h⟩
      | some a =>
        rw [h] at call
        exact .inr call.1.same

theorem unchanged {cap : Nat} (h : LocalReceipt j f cap true [] (project j f.owner)) :
    ∃ a, run j f = some a ∧ a.pending.ledger = j.ledger := by
  obtain ⟨cost,need,_,_,eq⟩ := h
  rw [patch_project] at eq
  split at eq <;> exact ⟨_,eq,rfl⟩

def Unavailable (j : State) (f : Frame) (s : DSL.State) : Prop :=
  ∃ d t, Decodes (quoteMethod d t) (Pure.input f) ∧ amount f ≠ 0 ∧
    preparationCost j f ≤ f.gas ∧ ∃ target : Address, DSL.Exchange.token s = target.val ∧
    Missing (prepared j f (landing d t)) target

theorem QuoteFrame.same (q : QuoteFrame j f s d t)
    (ok : Decodes (quoteMethod d t) (Pure.input f)) :
    (run j f = none ∧ Unavailable j f s) ∨
    ∃ a, run j f = some a ∧ a.pending.ledger = j.ledger := by
  unfold QuoteFrame at q
  split at q
  · exact .inr (unchanged q.2)
  next pos =>
    obtain ⟨token,slot,_,call⟩ := q
    unfold Live at call
    split at call
    · exact .inr ⟨_,call,rfl⟩
    next paid =>
      rcases call.same with ⟨absent,missing⟩ | done
      · exact .inl ⟨absent,d,t,ok,pos,Nat.le_of_not_lt paid,token,slot,missing⟩
      · exact .inr done

theorem emptyCode (plain : Calls.precompile f.codeAt = false)
    (empty : j.ledger.code f.codeAt = []) :
    run j f = some ⟨j,.returned [],f.gas,[]⟩ := by
  have small (i : EVM.Input) (e : EVM.Storage.Env) (st : EVM.Storage.State) :
      EVM.Storage.step [] i e {} st = .halt 0 false [] := by rfl
  have done : step (start j f) = .halt (.returned []) f.gas := by
    rw [step,show Execution.image (start j f) = [] from empty]
    change (match EVM.Storage.step [] (Pure.input f) (context j f) {} (project j f.owner) with
      | .next cost guard b s => advance (start j f) cost guard b (patch j f.owner s)
      | .halt cost reverted data =>
        if f.gas < cost then .halt .exception 0
        else .halt (if reverted then .reverted data else .returned data) (f.gas-cost)
      | .exception => .halt .exception 0
      | .unsupported => extra (start j f)) = _
    simp [small]
  exact (fromEntry plain).trans (halt done j)

/-- A certified reserve reader at the token address is sufficient to
    exclude unsupported executions even for less than one unit of gas. -/
def Known (j : State) (f : Frame) (s : DSL.State) : Prop :=
  ∀ token : Address, DSL.Exchange.token s = token.val →
    Calls.precompile token = false ∧ (j.ledger.code token = [] ∨ j.ledger.code token = Token.code ∧
    ∃ asset, DSL.Examples.Token.Reachable asset ∧
      (Token.Cell.balance f.owner.val).Matches (project j token) asset)

theorem Known.available (known : Known j f s) : ¬ Unavailable j f s := by
  rintro ⟨d,t,_,_,_,token,slot,_,_,bad⟩
  obtain ⟨native,reader⟩ := known token slot
  let p := prepared j f (landing d t)
  have same : p.journal.ledger = j.ledger := initialLedger j f _
  rcases reader with empty | ⟨installed,asset,valid,cell⟩
  · have img : p.journal.ledger.code token = [] := by rw [same,empty]
    have h := emptyCode (j:=Balance.entry p token) (f:=Balance.child p token)
      (by unfold Balance.child; exact native) (by unfold Balance.entry Balance.child; exact img)
    exact Option.some_ne_none _ (h.symm.trans bad)
  have owner : p.env.owner = f.owner := (preparedContext j f (landing d t)).2.2.1
  have img : p.journal.ledger.code token = Token.code := by rw [same,installed]
  have entry : (Token.Cell.balance p.env.owner.val).Matches (project p.journal token) asset := by
    unfold Token.Cell.Matches
    simp only [owner,project,same]
    exact cell
  have ran := (Token.Fixed.literalBalanceOf img native valid entry).2.call
  exact Option.some_ne_none _ (ran.symm.trans bad)

end FormalEVM.Exchange

import FormalEVM.IR.Auto.ServiceReserveHistory
import FormalEVM.IR.Auto.ServiceTradeEntry

/-! Composition rules for successful continuations. No assumptions on the
    entry predicate, caller's gas, outer snapshot or destination code. -/
namespace FormalEVM.IR.Auto
open World World.Execution ServiceReserveHistory
set_option maxRecDepth 16000
set_option maxHeartbeats 600000

variable {j : State} {f : World.Frame} {o : Outcome}

theorem ServiceReplay.Entered.success {guard : Prop} {k : Nat → Option Outcome}
    (path : Entered j f guard k)
    (ran : run j f = some o) (ok : o.exit.success = true) :
    guard ∧ ¬ Gate.locked j f.owner ∧ ∃ g, 115 + g ≤ f.gas ∧ k g = some o := by
  obtain ⟨g,eq⟩ := path
  rw [eq] at ran
  prune_failures ran with ok
  exact ⟨by assumption,by assumption,g,Nat.le_of_not_lt (by assumption),ran⟩

namespace ServiceQuoteResult
variable {code : EVM.Bytes} {p : Process} {token : Address}
  {query reject exit resume head : Nat} {s : ServiceReserve.Site} {xs : List Nat}
  {dir : DSL.Exchange.Direction} {e : DSL.Exchange.Exact} {k : StaticWord.Continuation}

/-- The same reserve explains the recorded read, the arithmetic result,
    the protected external subtree and the actual continuation stack. -/
def Priced (code : EVM.Bytes) (p : Process) (token : Address)
    (query reject exit : Nat) (s : ServiceReserve.Site) (resume : Nat)
    (dir : DSL.Exchange.Direction) (e : DSL.Exchange.Exact) (head : Nat) (xs : List Nat)
    (k : StaticWord.Continuation) (o : Outcome) (post : Process → Nat → Nat → Prop) : Prop :=
  ∃ b n x, Ready code p token query reject exit s resume dir e head xs b x ∧
    Read p token b.observations n ∧ Locked p.env.owner token p.observations b.observations n ∧
    EVM.read 32 b.cpu.memory = n ∧ quote (snapshot p) dir e n = .success x ∧
    k b x = some o ∧ post b n x

theorem outcome_success {post : Process → Nat → Nat → Prop}
    (checked : ServiceReserve.Checked code query reject s)
    (img : image p = code) (owner : p.env.codeAt = p.env.owner)
    (slot : (project p.journal p.env.owner).current 0 = token.val)
    (eq : outcome j p token query reject exit s resume dir e head xs k = some o)
    (ok : o.exit.success = true)
    (more : ∀ b n x, Ready code p token query reject exit s resume dir e head xs b x →
      Read p token b.observations n → quote (snapshot p) dir e n = .success x → k b x = some o → post b n x) :
    Priced code p token query reject exit s resume dir e head xs k o post := by
  have localCode : p.journal.ledger.code p.env.owner = code := by rw [←owner]; exact img
  obtain ⟨b,n,h,cont⟩ := readReserve_success img slot eq ok
  unfold priced at cont
  dsimp only at cont
  prune_failures cont with ok
  rename_i x value
  rw [value] at cont
  unfold Market.Exact.low at cont
  prune_failures cont with ok
  rename_i paid
  have next := h.advance (resume:=resume) value (Nat.le_of_not_lt paid)
  exact ⟨_,n,x,next,h.history,h.reads checked localCode,h.word,value,cont,more _ _ _ next h.history value cont⟩

end ServiceQuoteResult
end FormalEVM.IR.Auto

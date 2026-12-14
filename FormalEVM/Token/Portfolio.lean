import FormalEVM.Token.TransferSettlement

/-! Composition at a shared exchange journal. A second call uses the
    updated token's state if the addresses alias, and the prior token's
    state otherwise. Neither the refund counter nor the log is reset. -/
namespace FormalEVM.Token.Fixed
open World World.Execution World.Execution.Transfer
set_option maxRecDepth 16000

structure Attached (spec : DSL.Contract) (keys : Scope) (token : Address)
    (j : State) (s : DSL.State) : Prop where
  cert : Runtime spec (j.ledger.code token)
  ordinary : Calls.precompile token = false
  valid : Reachable spec s
  matchesState : Represents keys (project j token) s

variable {spec : DSL.Contract} {keys : Scope} {token addr : Address} {j j' : State} {s : DSL.State}
  {p : Process} {r : Request} {rest : List Nat} {out : DSL.Outcome} {next : DSL.State}
  {bill : TransferBill}

theorem Attached.frame (a : Attached spec keys token j s)
    (code : j'.ledger.code token = j.ledger.code token)
    (current : j'.ledger.state.current token = j.ledger.state.current token) :
    Attached spec keys token j' s := by
  refine ⟨by rw [code]; exact a.cert,a.ordinary,a.valid,?_⟩
  intro cell active
  change j'.ledger.state.current token cell.slot = _
  rw [current]
  exact a.matchesState cell active

theorem Attached.transfer (a : Attached spec keys token p.journal s)
    (site : Site p token r rest) (scope : TransferScope keys p r) :
    ∃ out next bill, TransferReport spec keys p token r s out next bill :=
  transferCall a.cert a.ordinary a.valid a.matchesState site.fit scope

theorem Attached.after (a : Attached spec keys token p.journal s)
    (h : TransferReport spec keys p token r s out next bill) (rest : List Nat) :
    Attached spec keys token (bill.afterCall p token r rest).journal (bill.state p token s next) := by
  obtain ⟨valid,rep⟩ := h.preserves a.valid a.matchesState rest
  exact ⟨by rw [(h.unchanged rest).1]; exact a.cert,a.ordinary,valid,rep⟩

theorem Attached.other {spec' keys' s'}
    (a : Attached spec' keys' addr p.journal s')
    (h : TransferReport spec keys p token r s out next bill) (rest : List Nat) (ne : addr ≠ token) :
    Attached spec' keys' addr (bill.afterCall p token r rest).journal s' :=
  a.frame (congrFun (h.unchanged rest).1 _) (h.other rest ne).1

/-- The fresh report is for the actual journal of the next site. Internal
    parent opcodes may change gas, stack, memory, the pool's storage, logs
    and warmth. Only the token code and its current slots need to agree. -/
theorem Attached.repeat {q : Process} {r' : Request} {rest' : List Nat}
    (a : Attached spec keys token p.journal s)
    (h : TransferReport spec keys p token r s out next bill) (rest : List Nat)
    (code : q.journal.ledger.code token = (bill.afterCall p token r rest).journal.ledger.code token)
    (current : q.journal.ledger.state.current token =
      (bill.afterCall p token r rest).journal.ledger.state.current token)
    (site : Site q token r' rest') (scope : TransferScope keys q r') :
    ∃ out' next' bill', TransferReport spec keys q token r' (bill.state p token s next) out' next' bill' :=
  ((a.after h rest).frame code current).transfer site scope

/-- Portfolio membership, the token specification and its observable scope
    are fixed. Each instruction supplies its own physical journal. -/
def Portfolio (assets : Address → Prop) (specs : Address → DSL.Contract) (scopes : Address → Scope)
    (j : State) (books : Address → DSL.State) : Prop :=
  ∀ token, assets token → Attached (specs token) (scopes token) token j (books token)

namespace Portfolio

variable {assets : Address → Prop} {specs : Address → DSL.Contract} {scopes : Address → Scope}
  {books : Address → DSL.State}

def replace (books : Address → DSL.State) (token : Address) (s : DSL.State) :=
  fun a => if a = token then s else books a

theorem frame (all : Portfolio assets specs scopes j books)
    (code : j'.ledger.code = j.ledger.code)
    (current : ∀ a, assets a → j'.ledger.state.current a = j.ledger.state.current a) :
    Portfolio assets specs scopes j' books :=
  fun a member => (all a member).frame (congrFun code _) (current a member)

theorem read (all : Portfolio assets specs scopes p.journal books)
    {a : Outcome} (ran : run (Balance.entry p token) (Balance.child p token) = some a)
    (rest : List Nat) :
    Portfolio assets specs scopes (Balance.finish p token rest a).journal books := by
  apply all.frame
  · rw [Balance.ledger ran]
  · intro asset _
    rw [Balance.ledger ran]

theorem after (all : Portfolio assets specs scopes p.journal books)
    (h : TransferReport (specs token) (scopes token) p token r (books token) out next bill)
    (rest : List Nat) :
    Portfolio assets specs scopes (bill.afterCall p token r rest).journal
      (replace books token (bill.state p token (books token) next)) := by
  intro addr member
  unfold replace
  split
  next eq =>
    subst addr
    exact (all token member).after h rest
  next ne => exact (all addr member).other h rest ne

/-- All budgets, including failure to pay for CALL itself. If execution
    continues the new portfolio is valid for any subsequent use. -/
theorem execute (all : Portfolio assets specs scopes p.journal books)
    (member : assets token) (site : Site p token r rest)
    (scope : TransferScope (scopes token) p r) :
    (p.env.gas < Transfer.fee p token ∧
      ∀ entry, eval entry p = some ⟨entry,.exception,0,p.observations⟩) ∨
    (Transfer.fee p token ≤ p.env.gas ∧ ∃ out next bill,
      TransferReport (specs token) (scopes token) p token r (books token) out next bill ∧
      (∀ entry, eval entry p = eval entry (bill.afterCall p token r rest)) ∧
      Portfolio assets specs scopes (bill.afterCall p token r rest).journal
        (replace books token (bill.state p token (books token) next))) := by
  by_cases low : p.env.gas < Transfer.fee p token
  · exact .inl ⟨low,site.low low⟩
  obtain ⟨o,t,b,h⟩ := (all token member).transfer site scope
  exact .inr ⟨Nat.le_of_not_lt low,o,t,b,h,fun entry =>
    (h.execute site entry).trans (ite_eq_right low),all.after h rest⟩

end Portfolio
end FormalEVM.Token.Fixed

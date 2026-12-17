import FormalEVM.IR.Auto.Batch.ForecastWorld

/-! Exact prices for the declared inputs, with no supplied trace or gas oracle.
    The sufficient frame budget remains a separate, quantified guarantee. -/
namespace FormalEVM.IR.Auto.Batch.Timed.Calls.Forecast
open EVM World.Execution DSL.Fixed FrameProof
set_option maxHeartbeats 1200000

structure Receipt where
  intrinsic : Nat
  gross : Nat
  refund : Nat
  logs : List Storage.Log
  children : List Observation

def Receipt.used (r : Receipt) := r.gross - r.refund

def bill (q : Query) (frame : Nat) (o : Outcome) : Receipt :=
  let base := q.data.foldl (fun n b => n + if b == 0 then 4 else 16) 21000
  let gross := base + (frame - o.gasLeft)
  let post := o.pending.ledger.state
  ⟨base,gross,Storage.cappedRefund gross post.refund,post.logs,o.observed⟩

abbrev Quote := Answer × Receipt
def Quoted (c : Bytes) (b : Batch) (st : Storage.State) (l : Ledger)
    (q : Query) (x : Quote) :=
  ∃ o, World.Execution.run (snapshot c b st l q) (direct b q x.1.frame) = some o ∧
    o.exit = .returned (payload x.1.returns) ∧ bill q x.1.frame o = x.2

def Quotes (c : Bytes) (b : Batch) (st : Storage.State) (l : Ledger) :
    List Query → List Quote → Prop
  | [], [] => True
  | q::qs, x::xs => Quoted c b st l q x ∧ Quotes c b st l qs xs
  | _, _ => False

def costs (c : Bytes) (b : Batch) (st : Storage.State) (l : Ledger) :
    (qs : List Query) → (os : List Answer) →
      Option {xs : List Quote // xs.map Prod.fst = os ∧ Quotes c b st l qs xs}
  | [], [] => some ⟨[],rfl,True.intro⟩
  | q::qs, a::os => do
    match run : World.Execution.run (snapshot c b st l q) (direct b q a.frame) with
    | none => none
    | some o =>
      if ok : o.exit = .returned (payload a.returns) then
        let tail ← costs c b st l qs os
        return ⟨(a,bill q a.frame o)::tail.val,by simp [tail.property.1],
          ⟨o,run,ok,rfl⟩,tail.property.2⟩
      else none
  | _, _ => none

def Priced (c : Bytes) (b : Batch) (p : Timed.Plan) (xs : List Quote) :=
  ∃ l, prepare b.client b.certifiedTokens = some l ∧
    Quotes c b (state p (deploy b 0) b.args) l b.requests xs

def price {P : List Answer → Prop} (c : Bytes) (b : Batch) (p : Timed.Plan)
    (reports : Option {as' : List Answer // P as'}) :
    Option {xs : List Quote // P (xs.map Prod.fst) ∧ Priced c b p xs} := do
  let result ← reports
  match seed : prepare b.client b.certifiedTokens with
  | none => none
  | some l =>
    let bills ← costs c b (state p (deploy b 0) b.args) l b.requests result.val
    return ⟨bills.val,bills.property.1.symm ▸ result.property,l,seed,bills.property.2⟩

end FormalEVM.IR.Auto.Batch.Timed.Calls.Forecast

import FormalEVM.IR.Auto.ServiceReserveHistory

/-! Negative reserve replies. A failed parent transaction alone says nothing
    about the child. Use the run at the checked STATICCALL site, preserving the
    full EVM observations even when the caller cannot afford its final REVERT. -/
namespace FormalEVM.IR.Auto
open World Market
open World.Execution hiding Invocation Action
open ServiceReserve (atQuery)
open ServiceRouteSource (Reads)
set_option maxRecDepth 18000

namespace ServiceReserveHistory

variable {q : Process} {token : Address} {a : Outcome}

/-- The query reached the child and its actual reply was not a word.
    Pre-call exhaustion and depth refusal cannot produce this witness. -/
structure Failure (q : Process) (token : Address) (a : Outcome) : Prop where
  access : StaticRead.fee (Query.ready q) token ≤ (Query.ready q).env.gas
  depth : q.journal.depth + 1 ≤ 1024
  ran : run (Query.entry q token) (Query.child q token) = some a
  bad : PeerCall.result a.exit = none

def answer (e : Exit) : DSL.Service.Answer := .abi (Wire.decode .uint e).reply

def event (pool token : Address) (e : Exit) : DSL.Service.Effect :=
  .call (Request.read token pool) (answer e)

def subtree (q : Process) (token : Address) (a : Outcome) : List Observation :=
  ⟨.staticCall,Query.child q token,a.exit,a.gasLeft⟩ :: a.observed

def remaining (q : Process) (token : Address) (a : Outcome) :=
  let p := Query.ready q
  p.env.gas - (StaticRead.fee p token + (StaticRead.grant p token - a.gasLeft))

/-- The failure guard and REVERT cost 32. Either exit restores the original
    journal, including the pre-call transient lock. -/
def rollback (j : State) (q : Process) (token : Address) (a : Outcome) : Outcome :=
  let gas := remaining q token a
  ⟨j,if gas < 32 then .exception else .reverted [],gas - 32,q.observations ++ subtree q token a⟩

theorem Failure.query (h : Failure q token a) (j : State) (head ret : Nat) (xs : List Nat)
    (k : Process → Option Outcome) :
    Market.Exact.query j q token head ret xs k =
      Gate.rejected j (Query.finish q token head ret xs a) 32 := by
  have depth : ¬ ((Query.ready q).journal.depth + 1 > 1024) := Nat.not_lt.mpr h.depth
  simp only [Market.Exact.query,ite_eq_right (Nat.not_lt.mpr h.access),ite_eq_right depth,h.ran,
    Option.bind,h.bad,Option.isSome_none,Bool.false_eq_true,↓reduceIte]

theorem Failure.rejected (h : Failure q token a) (j : State) (head ret : Nat) (xs : List Nat) :
    Gate.rejected j (Query.finish q token head ret xs a) 32 = some (rollback j q token a) := by
  have gas : (Query.finish q token head ret xs a).env.gas = remaining q token a :=
    StaticRead.exactGas (p := Query.ready q) (target := token)
      (args := Balance.query q.env.owner) h.ran _
  simp only [Gate.rejected,gas,rollback]
  split
  next low => rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt low)]; rfl
  · rfl

theorem query_failure (h : Failure q token a) (j : State) (head ret : Nat) (xs : List Nat)
    (k : Process → Option Outcome) :
    Market.Exact.query j q token head ret xs k = some (rollback j q token a) := by
  rw [h.query,h.rejected]

/-- Read history from the actual rejected process, including all nested
    calls. Neither a successful ABI result nor a successful outer exit is required. -/
theorem rejected_reads {j : State} {o : Outcome} {head ret reject cost : Nat} {xs : List Nat}
    (ran : run (Query.entry q token) (Query.child q token) = some a)
    (gate : Gate.Installed (q.journal.ledger.code q.env.owner) reject)
    (held : Gate.locked q.journal q.env.owner) (before : q.observations = [])
    (eq : Gate.rejected j (Query.finish q token head ret xs a) cost = some o) :
    Reads q.env.owner [answer a.exit] [event q.env.owner token a.exit] o.observed := by
  have obs : o.observed = (Query.finish q token head ret xs a).observations := by
    unfold Gate.rejected at eq
    split at eq <;> cases eq <;> rfl
  change o.observed = q.observations ++ subtree q token a at obs
  rw [obs,before,List.nil_append,←List.append_nil (subtree q token a)]
  exact Reads.cons ran (Query.blocked gate held ran).1 (match_decoded_query q token a) .nil

theorem Failure.reads (h : Failure q token a) {reject : Nat}
    (gate : Gate.Installed (q.journal.ledger.code q.env.owner) reject)
    (held : Gate.locked q.journal q.env.owner)
    {rs tr tail} (reads : Reads q.env.owner rs tr tail) :
    Reads q.env.owner (answer a.exit :: rs) (event q.env.owner token a.exit :: tr)
      (subtree q token a ++ tail) :=
  Reads.cons h.ran (Query.blocked gate held h.ran).1 (match_decoded_query q token a) reads

theorem Failure.static (h : Failure q token a) :
    ∀ o ∈ a.observed, o.frame.readOnly = true := (readOnly h.ran rfl).2

/-- Exhaustion before STATICCALL and depth refusal are silent. A negative
    child has an exact refusal receipt. A word still needs gas for the
    successful jump, and the continuation itself can also fail. -/
inductive Branch (j : State) (q : Process) (token : Address) (head ret : Nat)
    (xs : List Nat) (k : Process → Option Outcome) (o : Outcome) : Prop where
  | silent (restore : o.pending = j) (failed : o.exit.success = false)
      (before : o.observed = q.observations)
  | failed (a : Outcome) (h : Failure q token a)
      (eq : Gate.rejected j (Query.finish q token head ret xs a) 32 = some o)
  | word (a : Outcome) (n : Nat) (ran : run (Query.entry q token) (Query.child q token) = some a)
      (ok : PeerCall.result a.exit = some n)
      (resume : Market.Exact.low j (Query.finish q token head ret xs a) 38
        (k (Query.back q token head ret xs a)) = some o)

theorem query_cases {j : State} {head ret : Nat} {xs : List Nat} {o : Outcome}
    {k : Process → Option Outcome}
    (eq : Market.Exact.query j q token head ret xs k = some o) :
    Branch j q token head ret xs k o := by
  unfold Market.Exact.query at eq
  dsimp only at eq
  split at eq
  · cases eq; exact .silent rfl rfl rfl
  next access =>
    split at eq
    · unfold Gate.rejected at eq
      split at eq <;> cases eq <;> exact .silent rfl rfl rfl
    next depth =>
      obtain ⟨a,ran,eq⟩ := Option.bind_eq_some_iff.mp eq
      cases r : PeerCall.result a.exit with
      | none =>
        exact .failed a ⟨Nat.le_of_not_lt access,Nat.le_of_not_lt depth,ran,r⟩
          (by simpa only [r,Option.isSome_none,Bool.false_eq_true,↓reduceIte] using eq)
      | some n =>
        exact .word a n ran r (by simpa only [r,Option.isSome_some,↓reduceIte] using eq)

open DSL.Exchange.Full.Liquidity
open DSL.Service (Execution Answer Invocation)

theorem answer_cases {e : Exit} (bad : PeerCall.result e = none) :
    answer e = .abi .malformed ∨ answer e = .abi .reverted := by
  unfold PeerCall.result at bad
  cases dec : Wire.decode .uint e <;> rw [dec] at bad <;>
    first | contradiction | simp [answer,dec,Wire.Decoded.reply]

/-- Direct bridge to the reduced exchange model used by generated
    admission proofs. No price or settlement postcondition is required. -/
theorem Failure.ask (h : Failure q token a) (st : DSL.State) (tr : Trace)
    (k : Nat → List Answer → Trace → Verdict) :
    DSL.Exchange.Full.Liquidity.ask st [answer a.exit] tr token.val balanceOf [q.env.owner.val] k =
      some (⟨.failure .empty,tr ++ [event q.env.owner token a.exit]⟩,st) := by
  unfold event
  rcases answer_cases h.bad with bad | bad <;> rw [bad] <;> rfl

/-- The same child determines the sole failed effect. The rest of the
    program is arbitrary and no reply for any later action is consumed. -/
theorem Failure.step (h : Failure q token a) {c : DSL.Context}
    (asset : c.read (.scalar "token") = token.val)
    (pool : c.read (.scalar "$self") = q.env.owner.val)
    (rs : List Answer) (tr : Trace) (vs : List Nat) (us : List DSL.Update)
    (actions : List DSL.Service.Action) (ts : List DSL.Ty) (ys : List DSL.Expr) :
    DSL.Exchange.Full.Liquidity.run c (live (answer a.exit :: rs) tr vs us)
        (Term.readReserve :: actions) ts ys =
      done rs (tr ++ [event q.env.owner token a.exit]) us := by
  rw [run_cons,reserve_action asset pool]
  have stopped :
      (live (answer a.exit :: rs) tr vs us).invoke c.static (Request.read token q.env.owner) =
        some (live rs (tr ++ [event q.env.owner token a.exit]) vs us).fail := by
    unfold event
    rcases answer_cases h.bad with bad | bad <;> rw [bad] <;>
      simp [Execution.invoke,Invocation.amount,Request.read,live]
  rw [stopped]
  exact run_stopped c _ _ _ _ _ _ _ _

end ServiceReserveHistory

open ServiceReserveHistory
variable {p : Process} {token : Address} {pc reject head : Nat} {s : ServiceReserve.Site}
  {xs : List Nat} {a : Outcome} {code : EVM.Bytes}

theorem ServiceQuoteResult.readReserve_cases {j : State} {o : Outcome}
    {k : StaticWord.Continuation} (eq : readReserve j p token pc s head xs k = some o) :
    Branch j (atQuery p pc s head xs) token head s.reserve xs
      (fun b => k b (EVM.read 32 b.cpu.memory)) o := by
  unfold readReserve at eq
  dsimp only at eq
  repeat' first
    | exact query_cases eq
    | split at eq
    | cases eq; exact .silent rfl rfl rfl

/-- Access being paid after the initial deductions already implies that
    both the acquisition and the memory preparation could be afforded. -/
theorem ServiceQuoteResult.readReserve_failure (rw : p.env.readOnly = false)
    (h : Failure (atQuery p pc s head xs) token a) (j : State) (k : StaticWord.Continuation) :
    readReserve j p token pc s head xs k =
      some (rollback j (atQuery p pc s head xs) token a) := by
  let q := atQuery p pc s head xs
  have fuel : 2 ≤ q.env.gas - Query.fee q := Nat.le_trans (Nat.le_add_right 2 _) h.access
  have fee : Query.fee q ≤ q.env.gas := by omega
  have enough : 122 ≤ p.env.gas := by
    change 2 ≤ p.env.gas - 105 - 17 - Query.fee q at fuel
    omega
  dsimp only [q] at fee
  simp only [readReserve,rw,Bool.false_eq_true,↓reduceIte,ite_eq_right (Nat.not_lt.mpr enough),
    ite_eq_right (Nat.not_lt.mpr fee)]
  exact query_failure h j _ _ _ _

/-- Discharge real execution directly from a validated read site. A failed
    reply needs no proof obligations downstream of the query. -/
theorem ServiceReserve.Checked.failure (checked : ServiceReserve.Checked code pc reject s)
    (img : image p = code) (cpu : p.cpu = ⟨s.acquire,head::xs,[]⟩)
    (asset : (project p.journal p.env.owner).current 0 = token.val)
    (width : xs.length ≤ 1016) (rw : p.env.readOnly = false)
    (h : Failure (atQuery p pc s head xs) token a) (j : State) :
    World.Execution.eval j p = some (rollback j (atQuery p pc s head xs) token a) := by
  refine Eq.trans (checked.withContinuation img cpu asset width j (fun _ _ => none) ?_)
    (ServiceQuoteResult.readReserve_failure rw h j _)
  intro b n ans
  obtain ⟨r,ran,ok,_⟩ := ans.receipt
  have same := Option.some.inj (ran.symm.trans h.ran)
  rw [same,h.bad] at ok
  contradiction

theorem ServiceReserve.Checked.failure_reads (checked : ServiceReserve.Checked code pc reject s)
    (owner : p.journal.ledger.code p.env.owner = code)
    (h : Failure (atQuery p pc s head xs) token a) :
    Reads p.env.owner [answer a.exit] [event p.env.owner token a.exit]
      (subtree (atQuery p pc s head xs) token a) := by
  have path := h.reads (reject := reject)
    (by change Gate.Installed (p.journal.ledger.code p.env.owner) _
        rw [owner]; exact checked.gate) (Gate.acquired p) .nil
  rw [List.append_nil] at path
  exact path

end FormalEVM.IR.Auto

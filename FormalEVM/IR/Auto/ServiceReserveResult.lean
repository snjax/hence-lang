import FormalEVM.IR.Auto.ServiceReserveHistory
import FormalEVM.IR.Auto.ServiceRevertHistory
import FormalEVM.DSL.Exchange.Quote

/-! Lift the same reserve observation into two different generated certificates.
    A quote witnesses its complete result. A guarded mutation witnesses the
    exact prefix of its observations at the resume PC, before later actions. -/
namespace FormalEVM.IR.Auto
open World Market ServiceReserveHistory
open World.Execution
set_option maxRecDepth 16000
set_option maxHeartbeats 550000

variable {code : EVM.Bytes} {p : Process} {token : Address} {pc reply exit reject : Nat}
  {j : State} {f : World.Frame} {o : Outcome}

namespace ServiceReserve
open ServiceQuoteResult

structure History (code : EVM.Bytes) (pc reject : Nat) (sites : Sites) : Prop extends
    Certificate code pc reject sites where
  resume : ∀ dir e, ∀ {p : Process} {token : Address} {head xs j o},
    image p = code → p.env.codeAt = p.env.owner →
    p.cpu = ⟨(sites dir e).acquire,head::xs,[]⟩ →
    (project p.journal p.env.owner).current 0 = token.val → xs.length ≤ 1016 →
    eval j p = some o → o.exit.success = true →
    ∃ b n, Answer code p token pc (sites dir e) head xs b n ∧
      Read p token b.observations n ∧ Locked p.env.owner token p.observations b.observations n ∧
      eval j b = some o

theorem Certificate.history {sites : Sites} (h : Certificate code pc reject sites) :
    History code pc reject sites := by
  refine ⟨h,?_⟩
  intro dir e p token head xs j o img direct cpu asset width eq ok
  have step := h.site dir e
  rw [step.withContinuation img cpu asset width j (fun b _ => eval j b) (by intros; rfl)] at eq
  obtain ⟨b,n,answer,finish⟩ := readReserve_success img asset eq ok
  have owner : p.journal.ledger.code p.env.owner = code := by rw [←direct]; exact img
  exact ⟨b,n,answer,answer.history,answer.reads step owner,finish⟩

end ServiceReserve

namespace ServiceQuotes
open QuoteReplay
variable {r : Route} {plan : Bucket.Plan}

private theorem exhausted {os : List Observation}
    (ok : o.exit.success = true) (eq : some (⟨j,.exception,0,os⟩ : Outcome) = some o) : False := by
  cases eq; contradiction

/-- A quote reads before acquiring any lock. Its child and descendants
    see the caller's entry ledger. Mutating methods use a different ledger
    after acquiring the gate and retain their existing Read rule. -/
structure QuotedRead (p : Process) (token : Address) (os : List Observation) (n : Nat) : Prop
    extends Read p token os n where
  tree : ServiceReplay.SnapshotReads p.journal p.env.owner [.abi (.returned n)]
    [effect p.env.owner token n] os

private theorem assessed {x : Nat} (empty : p.observations = [])
    (eq : assessment j p token r x reply exit reject = some o) (ok : o.exit.success = true) :
    ∃ n v, QuotedRead p token o.observed n ∧ o.exit = .returned (EVM.write 32 v) ∧
      DSL.Exchange.ordered r.direction r.exact (p.journal.ledger.balance p.env.owner) n x =
        .success v := by
  unfold assessment at eq
  dsimp only at eq
  split at eq
  · exact (exhausted ok eq).elim
  split at eq
  · exact (exhausted ok eq).elim
  split at eq
  · exact (denied ok eq).elim
  obtain ⟨a,ran,eq⟩ := Option.bind_eq_some_iff.mp eq
  cases word : PeerCall.result a.exit with
  | none => simp only [word] at eq; exact (denied ok eq).elim
  | some n =>
    simp only [word] at eq
    split at eq
    · exact (exhausted ok eq).elim
    unfold priced at eq
    dsimp only at eq
    cases result : DSL.Exchange.ordered r.direction r.exact (p.journal.ledger.balance p.env.owner) n x with
    | failure _ => simp only [result] at eq; exact (denied ok eq).elim
    | success v =>
      simp only [result,Gate.finalResult] at eq
      split at eq
      · exact (exhausted ok eq).elim
      cases eq
      have kept := Query.preserved ran word x r.resumeAt [reply]
      refine ⟨n,v,⟨ofQuery ran word kept rfl rfl,?_⟩,rfl,result⟩
      change ServiceReplay.SnapshotReads _ _ _ _ (Query.back p token x r.resumeAt [reply] a).observations
      rw [kept.observations,empty,List.nil_append,← List.append_nil (_ :: a.observed)]
      exact .child ran (Query.snapshot ran) (match_query p token a word) .nil

/-- The word fed to the quote is the one decoded from this exact read.
    The DSL state need only agree with this frame on the fields read. -/
def Observed (j : State) (f : World.Frame) (token : Address) (r : Route) (o : Outcome) : Prop :=
  ∃ n v, QuotedRead (start j f) token o.observed n ∧ o.exit = .returned (EVM.write 32 v) ∧
    ∀ s, DSL.Exchange.Valid s → DSL.Exchange.token s = token.val →
      s (.scalar "$self") = f.owner.val → s (.scalar "$balance") = j.ledger.balance f.owner →
      r.method.execute
        {sender:=f.sender.val,args:=[EVM.read 32 (f.data.drop 4)],read:=s,static:=f.readOnly} [.returned n] =
        some ⟨⟨.success v,[.call token.val DSL.Exchange.balanceOf [f.owner.val] .abi .closed (.returned n)]⟩,[]⟩

attribute [local irreducible] EVM.read prefixFee Pure.input Gate.rejected assessment

theorem receipt_success (eq : receipt j f plan token r pc reply exit = some o)
    (ok : o.exit.success = true) : Observed j f token r o := by
  unfold receipt at eq
  split at eq
  · split at eq
    · split at eq
      · exact (denied ok eq).elim
      next nz =>
        split at eq
        · exact (exhausted ok eq).elim
        obtain ⟨n,v,read,returned,price⟩ := assessed rfl eq ok
        refine ⟨n,v,⟨⟨read.fit,read.receipt⟩,read.tree⟩,returned,?_⟩
        intro s valid asset pool cash
        change DSL.Exchange.ordered r.direction r.exact (j.ledger.balance f.owner) n
          (EVM.read 32 (f.data.drop 4)) = _ at price
        have exec := DSL.Exchange.quote_exec (caller:=f.sender.val) (static:=f.readOnly)
          valid (EVM.read_lt 32 (f.data.drop 4)) r.direction r.exact [.returned n]
        have fit : n < 2^256 := read.fit
        simp [DSL.Exchange.quoteResult,nz,DSL.Exchange.response,fit,cash,price,
          DSL.Exchange.effect,asset,pool,-Nat.reducePow] at exec
        exact exec
    · exact (denied ok eq).elim
  · have refuse : (Gate.refusal j f.gas).exit.success = false := by
      unfold Gate.refusal
      split <;> rfl
    rw [Option.some.inj eq,ok] at refuse
    contradiction

structure History (raw : List Nat) (deps : DSL.Service.Imports) (code : EVM.Bytes)
    (plan : Bucket.Plan) (ts : ServiceReplay.Targets) (receiver : Nat)
    (hs : List ServiceReplay.Header) (rs : List ServiceReplay.Decoder)
    (routes : List Route) (pc reply exit : Nat) : Prop extends
    Execution raw deps code plan ts receiver hs rs routes pc reply exit where
  observed : ∀ (r : Route), r ∈ routes → ∀ (j : State) (f : World.Frame) (token : Address),
    j.ledger.code f.codeAt = code → Calls.precompile f.codeAt = false →
    Region.sig (Pure.input f) = EVM.methodID r.method.toSignature.canonical →
    (project j f.owner).current 0 = token.val → j.ledger.balance f.owner < EVM.modulus →
    ∀ o, World.Execution.run j f = some o → o.exit.success = true → Observed j f token r o

theorem Execution.history {raw deps ts receiver hs rs routes}
    (h : Execution raw deps code plan ts receiver hs rs routes pc reply exit) :
    History raw deps code plan ts receiver hs rs routes pc reply exit := by
  refine ⟨h,?_⟩
  intro r route j f token img native hit asset eth o eq ok
  rw [h.quotes r route j f token img native hit asset eth] at eq
  exact receipt_success eq ok

end ServiceQuotes
end FormalEVM.IR.Auto

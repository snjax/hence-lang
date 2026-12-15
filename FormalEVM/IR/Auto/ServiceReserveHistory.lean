import FormalEVM.IR.Auto.Success
import FormalEVM.IR.Auto.ServiceQuoteResult
import FormalEVM.IR.Auto.ServiceRouteHistory

/-! Successful reserve reads are identified by their EVM subtree and the
    reply decoded from that same subtree. The result can be used by a view
    (no lock) or inserted after earlier reads of a state-changing call. -/
namespace FormalEVM.IR.Auto
open World Market
open World.Execution hiding Invocation Action
open ServiceRouteSource (matchRead Reads)
open ServiceReserve (atQuery)
set_option maxRecDepth 18000

namespace ServiceReserveHistory

def effect (pool token : Address) (n : Nat) : DSL.Service.Effect :=
  .call (Request.read token pool) (.abi (.returned n))

def matched (pool token : Address) (n : Nat) (o : Observation) : Bool :=
  matchRead pool (Request.read token pool) (.abi (.returned n)) o

structure Read (p : Process) (token : Address) (os : List Observation) (n : Nat) : Prop where
  fit : n < EVM.modulus
  receipt : ∃ (j : State) (f : World.Frame) (a : Outcome), run j f = some a ∧
    let o : Observation := ⟨.staticCall,f,a.exit,a.gasLeft⟩
    matched p.env.owner token n o = true ∧ os = p.observations ++ (o :: a.observed) ∧
    ∀ v ∈ a.observed, v.frame.readOnly = true

variable {p q b : Process} {token : Address} {os : List Observation}
  {n head ret : Nat} {xs : List Nat} {a : Outcome}

theorem match_decoded_query (p : Process) (token : Address) (a : Outcome) :
    matchRead p.env.owner (Request.read token p.env.owner) (.abi (Wire.decode .uint a.exit).reply)
      ⟨.staticCall,Query.child p token,a.exit,a.gasLeft⟩ = true := by
  unfold matchRead Request.read
  dsimp only
  apply decide_eq_true
  exact ⟨rfl,rfl,congrArg (Option.map (fun i : EVM.Input => (i.data,i.value)))
    (Request.balanceMessage token p.env.owner),rfl,rfl,rfl,rfl,rfl⟩

theorem match_query (p : Process) (token : Address) (a : Outcome)
    (ok : PeerCall.result a.exit = some n) :
    matched p.env.owner token n ⟨.staticCall,Query.child p token,a.exit,a.gasLeft⟩ = true := by
  unfold matched
  rw [←PeerCall.reply.mp ok]
  exact match_decoded_query p token a

theorem ofQuery (ran : run (Query.entry q token) (Query.child q token) = some a)
    (ok : PeerCall.result a.exit = some n) (kept : Query.Preserved q b token head ret xs a n)
    (owner : q.env.owner = p.env.owner) (before : q.observations = p.observations) :
    Read p token b.observations n := by
  refine ⟨of_decide_eq_true (Wire.reply_fits (PeerCall.reply.mp ok)),_,_,_,ran,?_,?_,kept.static⟩
  · rw [←owner]; exact match_query q token a ok
  · rw [←before]; exact kept.observations

open DSL.Exchange.Full.Liquidity
open DSL.Service (Execution Answer Invocation)

theorem reserve_action {c : DSL.Context} (asset : c.read (.scalar "token") = token.val)
    (pool : c.read (.scalar "$self") = p.env.owner.val)
    (rs : List Answer) (tr : Trace) (vs : List Nat) (us : List DSL.Update) :
    let init := live rs tr vs us
    Execution.step c init Term.readReserve =
      init.invoke c.static (Request.read token p.env.owner) := by
    intro init
    change (do
      let some to := Term.asset.output .address {c with responses := vs} | return init.fail
      let some ns := DSL.wireArgs {c with responses := vs} balanceOf.inputs [Term.who] | return init.fail
      init.invoke c.static (.abi to 0 balanceOf ns .abi .closed)) = _
    simp [Term.asset,Term.who,DSL.Expr.output,DSL.Expr.eval,DSL.wireArgs,asset,pool,
      DSL.Ty.fits,balanceOf,Request.read,DSL.Exchange.balanceOf,-Nat.reducePow]

theorem Read.step (h : Read p token os n) {c : DSL.Context}
    (asset : c.read (.scalar "token") = token.val)
    (pool : c.read (.scalar "$self") = p.env.owner.val)
    (rs : List Answer) (tr : Trace) (vs : List Nat) (us : List DSL.Update)
    (actions : List DSL.Service.Action) (ts : List DSL.Ty) (ys : List DSL.Expr) :
    DSL.Exchange.Full.Liquidity.run c (live (.abi (.returned n) :: rs) tr vs us)
        (Term.readReserve :: actions) ts ys =
      DSL.Exchange.Full.Liquidity.run c (live rs (tr ++ [effect p.env.owner token n]) (vs ++ [n]) us)
        actions ts ys := by
  rw [run_cons,reserve_action asset pool]
  have fit : n < 2^256 := h.fit
  simp [Execution.invoke,Invocation.amount,Request.read,DSL.Exchange.balanceOf,
    DSL.Ty.fits,fit,live,effect,-Nat.reducePow]


/-- A guarded read can be spliced between earlier and later DSL events.
    The entire observed subtree is covered, even for an untrusted token. -/
def Locked (pool token : Address) (before os : List Observation) (n : Nat) : Prop :=
  ∃ logs, os = before ++ logs ∧
    ∀ {rs tr tail}, Reads pool rs tr tail →
      Reads pool (.abi (.returned n) :: rs) (effect pool token n :: tr) (logs ++ tail)

theorem lockedQuery {reject : Nat}
    (ran : World.Execution.run (Query.entry q token) (Query.child q token) = some a)
    (ok : PeerCall.result a.exit = some n) (kept : Query.Preserved q b token head ret xs a n)
    (gate : Gate.Installed (q.journal.ledger.code q.env.owner) reject)
    (held : Gate.locked q.journal q.env.owner) : Locked q.env.owner token q.observations b.observations n := by
  refine ⟨_,kept.observations,?_⟩
  intro rs tr tail reads
  exact Reads.cons ran (Query.blocked gate held ran).1 (match_query q token a ok) reads

theorem denied {o : Outcome} {j : State} {p : Process} {fee : Nat}
    (ok : o.exit.success = true) (eq : Gate.rejected j p fee = some o) : False := by
  exact impossibleRejection eq ok

/-- Invert a successful query even if its caller had already made calls.
    No syntactic condition is placed on the continuation. -/
theorem query_success {j : State} {p : Process} {token : Address} {head ret : Nat}
    {xs : List Nat} {k : Process → Option Outcome} {o : Outcome}
    (eq : Market.Exact.query j p token head ret xs k = some o) (ok : o.exit.success = true) :
    ∃ a n, run (Query.entry p token) (Query.child p token) = some a ∧
      PeerCall.result a.exit = some n ∧ k (Query.back p token head ret xs a) = some o := by
  unfold Market.Exact.query at eq
  dsimp only at eq
  prune_failures eq with ok
  obtain ⟨a,ran,eq⟩ := Option.bind_eq_some_iff.mp eq
  prune_failures eq with ok
  rename_i word
  obtain ⟨n,value⟩ := Option.isSome_iff_exists.mp word
  unfold Market.Exact.low at eq
  prune_failures eq with ok
  exact ⟨a,n,ran,value,eq⟩

end ServiceReserveHistory

namespace ServiceQuoteResult
open ServiceReserveHistory
variable {code : EVM.Bytes} {p b : Process} {token : Address}
  {pc reject head n : Nat} {s : ServiceReserve.Site} {xs : List Nat}
  {j : State} {k : StaticWord.Continuation} {o : Outcome}

theorem Answer.history (h : Answer code p token pc s head xs b n) :
    Read p token b.observations n := by
  obtain ⟨_,ran,word,_,kept⟩ := h.receipt
  exact ofQuery ran word kept rfl rfl

theorem Answer.reads (h : Answer code p token pc s head xs b n)
    (checked : ServiceReserve.Checked code pc reject s)
    (owner : p.journal.ledger.code p.env.owner = code) : Locked p.env.owner token p.observations b.observations n := by
  obtain ⟨_,ran,word,_,kept⟩ := h.receipt
  exact lockedQuery (q:=atQuery p pc s head xs) (reject:=reject) ran word kept
    (by change Gate.Installed (p.journal.ledger.code p.env.owner) _
        rw [owner]; exact checked.gate) (Gate.acquired p)

theorem readReserve_success (img : image p = code)
    (asset : (project p.journal p.env.owner).current 0 = token.val)
    (eq : readReserve j p token pc s head xs k = some o) (ok : o.exit.success = true) :
    ∃ b n, Answer code p token pc s head xs b n ∧ k b n = some o := by
  unfold readReserve at eq
  dsimp only at eq
  prune_failures eq with ok
  rename_i rw _ _
  obtain ⟨a,n,ran,word,finish⟩ := query_success eq ok
  obtain ⟨back,size,busy⟩ := ServiceReserve.response ran word
  rw [back.mload] at finish
  refine ⟨_,n,⟨⟨back.image.trans img,?_,size,back.readOnly.trans (Bool.eq_false_iff.mpr rw),
    ?_,?_,back.frame⟩,a,ran,word,rfl,back⟩,finish⟩
  · unfold snapshot; rw [back.ledger,back.frame]; rfl
  · rw [back.owner]; exact busy
  · rw [back.storage]; exact asset

end ServiceQuoteResult

end FormalEVM.IR.Auto

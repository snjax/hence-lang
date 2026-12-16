import FormalEVM.IR.Auto.ServiceReserveResult
import FormalEVM.IR.Auto.ServiceReserveFailure
import FormalEVM.IR.Auto.ServiceRevert
import FormalEVM.IR.Auto.ServiceRevertHistory

/-! Invert the certified quotation receipt for all checked layouts. The
    exchange does not hold a lock during a static query. Verify its full
    subtree against the ledger at service entry, including on bad replies. -/
namespace FormalEVM.IR.Auto.ServiceQuotes
open World World.Execution Market QuoteReplay ServiceReplay ServiceReserveHistory
open DSL.Exchange (ordered quoteResult)
set_option maxRecDepth 18000
set_option maxHeartbeats 450000

variable {plan : Bucket.Plan} {r : Route} {token : Address} {p : Process}
    {pc reply exit reject x : Nat} {j : State} {f : Frame} {o : Outcome} {bs : EVM.Bytes}

private theorem priceFailure {d e u v n err} (h : ordered d e u v n = .failure err) :
    err = .empty := by
  cases d <;> cases e <;> simp only [ordered,DSL.Exchange.price] at h <;>
    split at h <;> cases h <;> rfl

private theorem assessRevert (before : p.observations = [])
    (eq : assessment j p token r x reply exit reject = some o) (stop : o.exit = .reverted bs) :
    bs = [] ∧ ∃ ans : DSL.Reply,
      SnapshotReads p.journal p.env.owner [.abi ans]
        [.call (Request.read token p.env.owner) (.abi ans)] o.observed ∧
      ∀ s : DSL.State, s (.scalar "$balance") = p.journal.ledger.balance p.env.owner →
        DSL.Exchange.response s r.direction r.exact x ans = .failure .empty := by
  unfold assessment at eq
  dsimp only at eq
  follow_revert eq with stop
  split at eq
  next deep =>
    obtain ⟨empty,_,obs,_⟩ := Revert.rejected eq stop
    change o.observed = p.observations at obs
    rw [obs,before]
    exact ⟨empty,.reverted,.declined deep rfl .nil,fun _ _ => rfl⟩
  obtain ⟨a,ran,eq⟩ := Option.bind_eq_some_iff.mp eq
  have trace (obs : o.observed = p.observations ++ subtree p token a) :
      SnapshotReads p.journal p.env.owner [ServiceReserveHistory.answer a.exit] [ServiceReserveHistory.event p.env.owner token a.exit]
        o.observed := by
    rw [obs,before,List.nil_append,← List.append_nil (subtree p token a)]
    exact .child ran (Query.snapshot ran) (match_decoded_query p token a) .nil
  cases word : PeerCall.result a.exit with
  | none =>
    simp only [word] at eq
    obtain ⟨empty,_,obs,_⟩ := Revert.rejected eq stop
    refine ⟨empty,_,trace obs,?_⟩
    rcases answer_cases word with bad | bad <;> unfold ServiceReserveHistory.answer at bad <;>
      rw [DSL.Service.Answer.abi.inj bad] <;> exact fun _ _ => rfl
  | some n =>
    simp only [word] at eq
    follow_revert eq with stop
    unfold priced at eq
    dsimp only at eq
    split at eq
    next err failed =>
      obtain ⟨empty,_,obs,_⟩ := Revert.rejected eq stop
      refine ⟨empty,_,trace obs,?_⟩
      intro s balance
      have decoded := PeerCall.reply.mp word
      have fit : n < 2^256 := of_decide_eq_true (Wire.reply_fits decoded)
      rw [decoded,DSL.Exchange.response,ite_eq_left fit,balance,failed,priceFailure failed]
    exact (Revert.final eq stop).elim

attribute [local irreducible] EVM.read prefixFee Pure.input Gate.rejected assessment

theorem receipt_reverted (free : ¬ Gate.locked j f.owner) (allowed : Region.allowed 36 (Pure.input f))
    (eq : receipt j f plan token r pc reply exit = some o) (stop : o.exit = .reverted bs)
    {s : DSL.State} (asset : DSL.Exchange.token s = token.val)
    (pool : s (.scalar "$self") = f.owner.val) (cash : s (.scalar "$balance") = j.ledger.balance f.owner) :
    bs = [] ∧ ∃ (rs : List DSL.Reply) (tr : List DSL.Effect),
      SnapshotReads j f.owner (rs.map .abi) (tr.map DSL.Service.liftEffect) o.observed ∧
      ∀ extra, quoteResult s r.direction r.exact (EVM.read 32 (f.data.drop 4)) (rs ++ extra) =
        if extra = [] then some ⟨.failure .empty,tr⟩ else none := by
  unfold receipt at eq
  rw [ite_eq_left (Decidable.of_not_not free),ite_eq_left allowed] at eq
  split at eq
  next zero =>
    obtain ⟨empty,_,obs,_⟩ := Revert.rejected eq stop
    rw [obs]
    exact ⟨empty,[],[],.nil,fun extra => by cases extra <;> simp [quoteResult,zero]⟩
  next nz =>
    obtain ⟨empty,ans,trace,failed⟩ := assessRevert rfl (Revert.low eq stop).2 stop
    refine ⟨empty,[ans],[DSL.Exchange.effect s ans],?_,?_⟩
    · rw [DSL.Exchange.effect,asset,pool]
      exact trace
    intro extra
    cases extra <;> simp [quoteResult,nz,failed s cash]

end FormalEVM.IR.Auto.ServiceQuotes

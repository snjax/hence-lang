import FormalEVM.Market.Replay

/-! Postconditions for the inherited roles of any certified Market image.
    Only the persistent storage projection is carried between calls. Warming a
    slot in a getter, or an account in a quote, may change the full journal. -/
namespace FormalEVM.Market.Replay
open World World.Execution IR IR.Auto
open Exchange (Decodes Represents Uses)

attribute [local irreducible] run project
set_option maxRecDepth 16000

variable {actions : List Nat} {boot body : EVM.Bytes} {base total : Nat} {w : Witness}
  {j : State} {f : World.Frame} {o : Outcome} {live : LP.Scope} {s : DSL.State}
  {m : Exchange.Method}

/-- Recover the committed state from the metered local receipt. Neither the
    low-gas alternative nor a revert can supply a successful observation. -/
private theorem committed {cap : Nat} {rev : Bool} {data : EVM.Bytes} {st : EVM.Storage.State}
    (receipt : LocalReceipt j f cap rev data st)
    (ran : run j f = some o) (ok : o.exit.success = true) :
    rev = false ∧ project o.pending f.owner = st := by
  obtain ⟨_,_,_,_,eq⟩ := receipt
  rw [eq] at ran
  prune_failures ran with ok
  cases ran
  exact ⟨Bool.eq_false_iff.mpr (by assumption),project_patch ..⟩

theorem Checked.getterPreserved (h : Checked actions boot body base total w)
    (mem : m ∈ GetterReplay.methods) (img : j.ledger.code f.codeAt = body)
    (native : Calls.precompile f.codeAt = false) (free : ¬ Gate.locked j f.owner)
    (decoded : Decodes m (Pure.input f)) (rep : Represents live (project j f.owner) s)
    (valid : DSL.Exchange.Valid s) (uses : Uses live (context j f) (Pure.input f) m)
    (ran : run j f = some o) (ok : o.exit.success = true) :
    (project o.pending f.owner).current = (project j f.owner).current := by
  obtain ⟨_,_,tariff⟩ := h.views.run mem img native (Decidable.of_not_not free) decoded rep valid uses
  rw [(committed tariff.current ran ok).2]
  cases m <;> first | exact absurd mem (by decide) | rfl

theorem Checked.updatePost (h : Checked actions boot body base total w)
    (mem : m ∈ UpdateReplay.methods) (img : j.ledger.code f.codeAt = body)
    (native : Calls.precompile f.codeAt = false) (free : ¬ Gate.locked j f.owner)
    (decoded : Decodes m (Pure.input f)) (rep : Represents live (project j f.owner) s)
    (valid : DSL.Exchange.Valid s) (clean : DSL.Ambient.Clean s) (sep : LP.Separate live)
    (uses : Uses live (context j f) (Pure.input f) m)
    (ran : run j f = some o) (ok : o.exit.success = true) :
    ∃ t, (∃ n tr, Exchange.admits s (context j f) (Pure.input f) m ⟨.success n,tr⟩ t) ∧
      DSL.Exchange.Valid t ∧ DSL.Ambient.Clean t ∧ Represents live (project o.pending f.owner) t := by
  obtain ⟨out,t,spec,effect⟩ := h.updates.run mem img native (Decidable.of_not_not free) decoded rep valid sep uses
  generalize (out,t) = result at spec effect
  cases effect with
  | success _ v carry next _ receipt =>
    exact ⟨_,⟨_,_,(spec _ _).mpr rfl⟩,v,carry clean,(committed receipt ran ok).2.symm ▸ next⟩
  | failure receipt => exact (Bool.false_ne_true (committed receipt ran ok).1.symm).elim
  | staticViolation _ eq =>
    rw [eq] at ran
    exact (impossibleExit ran ok rfl).elim

open ServiceQuotes

attribute [local irreducible] EVM.read prefixFee Pure.input Gate.rejected assessment priced Query.back

private theorem assessmentLedger {p : Process} {token : Address} {r : QuoteReplay.Route}
    {x reply exit reject : Nat} (eq : assessment j p token r x reply exit reject = some o)
    (ok : o.exit.success = true) : o.pending.ledger = p.journal.ledger := by
  unfold assessment at eq
  dsimp only at eq
  prune_failures eq with ok
  obtain ⟨a,ran,eq⟩ := Option.bind_eq_some_iff.mp eq
  cases word : PeerCall.result a.exit with
  | none => simp only [word] at eq; exact (impossibleRejection eq ok).elim
  | some n =>
    simp only [word] at eq
    prune_failures eq with ok
    unfold priced at eq
    dsimp only at eq
    split at eq
    · exact (impossibleRejection eq ok).elim
    unfold Gate.finalResult at eq
    split at eq
    · exact (impossibleExit eq ok rfl).elim
    cases eq
    exact (Query.preserved ran word x r.resumeAt [reply]).ledger

/-- Preserve the ledger of the actual STATICCALL, without assuming anything
    about the callee's implementation or the accuracy of the returned word. -/
private theorem quoteLedger {plan : Bucket.Plan} {token : Address} {r : QuoteReplay.Route}
    {pc reply exit : Nat} (eq : receipt j f plan token r pc reply exit = some o)
    (ok : o.exit.success = true) : o.pending.ledger = j.ledger := by
  unfold receipt at eq
  prune_failures eq with ok
  exact assessmentLedger eq ok

theorem Checked.quotePreserved (h : Checked actions boot body base total w)
    {r : QuoteReplay.Route} {token : Address}
    (mem : r ∈ w.quotes) (img : j.ledger.code f.codeAt = body)
    (native : Calls.precompile f.codeAt = false)
    (hit : Region.sig (Pure.input f) = EVM.methodID r.method.toSignature.canonical)
    (asset : (project j f.owner).current 0 = token.val) (eth : j.ledger.balance f.owner < EVM.modulus)
    (ran : run j f = some o) (ok : o.exit.success = true) :
    (project o.pending f.owner).current = (project j f.owner).current := by
  rw [h.quotes.quotes r mem j f token img native hit asset eth] at ran
  unfold project
  exact congrArg (fun ledger => ledger.state.current f.owner) (quoteLedger ran ok)

end FormalEVM.Market.Replay

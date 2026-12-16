import FormalEVM.Market.Replay

/-! Observable results of inherited methods in any certified Market image.
    Relate the return bytes and events to the very same successful run
    that determines the poststate, including any external observation. -/
namespace FormalEVM.Market.Replay
open World World.Execution IR IR.Auto
open Exchange (Decodes Represents Uses)

attribute [local irreducible] run project
set_option maxRecDepth 16000

variable {actions : List Nat} {boot body : EVM.Bytes} {base total : Nat} {w : Witness}
  {j : State} {f : World.Frame} {o : Outcome} {live : LP.Scope} {s : DSL.State}
  {m : Exchange.Method}

def BaseReturn (j : State) (f : World.Frame) (s : DSL.State) (o : Outcome)
    (t : DSL.State) (m : Exchange.Method) : Prop :=
  ∃ n tr, Exchange.admits s (context j f) (Pure.input f) m ⟨.success n,tr⟩ t ∧
    o.exit = .returned (Exchange.output m n) ∧
    LP.Emitted (context j f) (project j f.owner) tr o.pending.ledger.state.logs ∧
    o.observed = []

/-- Recover the committed state from the metered local receipt. Neither the
    low-gas alternative nor a revert can supply a successful observation. -/
private theorem committed {cap : Nat} {rev : Bool} {data : EVM.Bytes} {st : EVM.Storage.State}
    (receipt : LocalReceipt j f cap rev data st)
    (ran : run j f = some o) (ok : o.exit.success = true) :
    rev = false ∧ project o.pending f.owner = st ∧
      o.exit = .returned data ∧ o.observed = [] := by
  obtain ⟨_,_,_,_,eq⟩ := receipt
  rw [eq] at ran
  prune_failures ran with ok
  cases ran
  have no : rev = false := Bool.eq_false_iff.mpr (by assumption)
  subst rev
  exact ⟨rfl,project_patch ..,rfl,rfl⟩

private theorem projectionLogs (j : State) (a : Address) :
    (project j a).logs = j.ledger.state.logs := by unfold project; rfl

theorem getterShape (mem : m ∈ GetterReplay.methods) (n : Nat) :
    Exchange.output m n = EVM.write 32 n ∧
    LP.Emitted (context j f) (project j f.owner) [] (Exchange.changes j f m).logs ∧
    (Exchange.changes j f m).current = (project j f.owner).current := by
  cases m <;> first | exact absurd mem (by decide) | exact ⟨rfl,.none,rfl⟩

theorem Checked.getterResult (h : Checked actions boot body base total w)
    (mem : m ∈ GetterReplay.methods) (img : j.ledger.code f.codeAt = body)
    (native : Calls.precompile f.codeAt = false) (free : ¬ Gate.locked j f.owner)
    (decoded : Decodes m (Pure.input f)) (rep : Represents live (project j f.owner) s)
    (valid : DSL.Exchange.Valid s) (uses : Uses live (context j f) (Pure.input f) m)
    (ran : run j f = some o) (ok : o.exit.success = true) :
    BaseReturn j f s o s m ∧ (project o.pending f.owner).current = (project j f.owner).current := by
  obtain ⟨n,spec,tariff⟩ := h.views.run mem img native (Decidable.of_not_not free) decoded rep valid uses
  obtain ⟨_,post,returned,observed⟩ := committed tariff.current ran ok
  have shape := getterShape (j := j) (f := f) mem n
  refine ⟨⟨n,[],(spec _ _).mpr ⟨rfl,rfl⟩,by rwa [shape.1],?_,observed⟩,?_⟩
  · rw [← projectionLogs _ f.owner,post]
    exact shape.2.1
  · rw [post]
    exact shape.2.2

theorem Checked.updateResult (h : Checked actions boot body base total w)
    (mem : m ∈ UpdateReplay.methods) (img : j.ledger.code f.codeAt = body)
    (native : Calls.precompile f.codeAt = false) (free : ¬ Gate.locked j f.owner)
    (decoded : Decodes m (Pure.input f)) (rep : Represents live (project j f.owner) s)
    (valid : DSL.Exchange.Valid s) (clean : DSL.Ambient.Clean s) (sep : LP.Separate live)
    (uses : Uses live (context j f) (Pure.input f) m)
    (ran : run j f = some o) (ok : o.exit.success = true) :
    ∃ t, BaseReturn j f s o t m ∧
      DSL.Exchange.Valid t ∧ DSL.Ambient.Clean t ∧ Represents live (project o.pending f.owner) t := by
  obtain ⟨out,t,spec,effect⟩ := h.updates.run mem img native (Decidable.of_not_not free) decoded rep valid sep uses
  generalize (out,t) = result at spec effect
  cases effect with
  | success _ v carry next logs receipt =>
    obtain ⟨_,post,returned,observed⟩ := committed receipt ran ok
    rw [←post] at logs next
    rw [projectionLogs] at logs
    exact ⟨_,⟨_,_,(spec _ _).mpr rfl,returned,logs,observed⟩,v,carry clean,next⟩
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
private theorem receiptLedger {plan : Bucket.Plan} {token : Address} {r : QuoteReplay.Route}
    {pc reply exit : Nat} (eq : receipt j f plan token r pc reply exit = some o)
    (ok : o.exit.success = true) : o.pending.ledger = j.ledger := by
  unfold receipt at eq
  prune_failures eq with ok
  exact assessmentLedger eq ok

theorem Checked.quoteLedger (h : Checked actions boot body base total w)
    {r : QuoteReplay.Route} {token : Address}
    (mem : r ∈ w.quotes) (img : j.ledger.code f.codeAt = body)
    (native : Calls.precompile f.codeAt = false)
    (hit : Region.sig (Pure.input f) = EVM.methodID r.method.toSignature.canonical)
    (asset : (project j f.owner).current 0 = token.val) (eth : j.ledger.balance f.owner < EVM.modulus)
    (ran : run j f = some o) (ok : o.exit.success = true) :
    o.pending.ledger = j.ledger := by
  rw [h.quotes.quotes r mem j f token img native hit asset eth] at ran
  exact receiptLedger ran ok

/-- The route must select the exact declaration in the parsed source.
    Equality of names alone does not justify substituting an implementation. -/
theorem Checked.quoteLookup (h : Checked actions boot body base total w)
    {r : QuoteReplay.Route} (mem : r ∈ w.quotes) :
    DSL.Exchange.contract.method r.method.name = some r.method := by
  obtain ⟨p,src,ok,_⟩ := h.entry.source
  have parsed := h.quotes.parsed
  unfold linked at parsed
  rw [ServiceReplay.translated src] at parsed
  have member : r.method ∈ p.base.contract.methods :=
    List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp (Bool.and_eq_true_iff.mp parsed).2 _ mem)).1
  simp only [DSL.Service.Program.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  have uniq : (p.base.contract.methods.map (·.name)).Nodup :=
    (List.nodup_append.mp ok.1.1.2).1
  rw [← (h.program src).2]
  unfold DSL.Contract.method
  cases eq : p.base.contract.methods.find? (·.name == r.method.name) with
  | none => exact False.elim (List.find?_eq_none.mp eq r.method member (by simp))
  | some y =>
    have name := List.find?_some eq
    exact congrArg some (ServiceGuardPrefix.byKey (fun d : DSL.Method => d.name) uniq
      (List.mem_of_find?_eq_some eq) member (eq_of_beq name))

/-- The observed token word is the DSL input. No assumption about its
    accuracy as a measure of reserves is required. -/
def QuoteReturn (j : State) (f : World.Frame) (s : DSL.State) (o : Outcome)
    (r : QuoteReplay.Route) : Prop :=
  ∃ (token : Address) (n v : Nat), DSL.Exchange.token s = token.val ∧
    ServiceReserveHistory.Read (start j f) token o.observed n ∧
    o.exit = .returned (EVM.write 32 v) ∧
    (Exchange.ambient j f).admits DSL.Exchange.contract r.method.name
      {sender:=f.sender.val,args:=[EVM.read 32 (f.data.drop 4)],read:=s,static:=f.readOnly}
      [.returned n]
      ⟨.success v,[.call token.val DSL.Exchange.balanceOf [f.owner.val] .abi .closed (.returned n)]⟩ s ∧
    o.pending.ledger.state.logs = j.ledger.state.logs

theorem Checked.quoteResult (h : Checked actions boot body base total w)
    {r : QuoteReplay.Route}
    (mem : r ∈ w.quotes) (img : j.ledger.code f.codeAt = body)
    (native : Calls.precompile f.codeAt = false)
    (hit : Region.sig (Pure.input f) = EVM.methodID r.method.toSignature.canonical)
    (rep : Represents live (project j f.owner) s) (valid : DSL.Exchange.Valid s)
    (clean : DSL.Ambient.Clean s) (env : (Exchange.ambient j f).Valid)
    (ran : run j f = some o) (ok : o.exit.success = true) :
    QuoteReturn j f s o r ∧ (project o.pending f.owner).current = (project j f.owner).current := by
  let token : Address := ⟨DSL.Exchange.token s,valid.metadata.token⟩
  obtain ⟨n,v,read,returned,exec⟩ :=
    h.quotes.observed r mem j f token img native hit rep.token env.balance o ran ok
  have ledger := h.quoteLedger (token := token) mem img native hit rep.token env.balance ran ok
  refine ⟨⟨token,n,v,rfl,read,returned,?_,by rw [ledger]⟩,?_⟩
  · have state := valid.inject env
    refine ⟨env,clean,clean,DSL.Exchange.valid,decide_eq_true f.sender.isLt,state.pre,?_⟩
    rw [h.quoteLookup mem]
    exact ⟨_,exec _ state rfl rfl rfl,rfl,fun k => ⟨Nat.zero_le _,rfl⟩,state.pre⟩
  · unfold project
    rw [ledger]

end FormalEVM.Market.Replay

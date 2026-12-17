import FormalEVM.IR.Auto.Batch.JournalReplay

/-! For a selected method issuing a single isolated STATICCALL, recover the
    dialogue from the execution tree and check it against both source ABIs.
    The caller's plan consumes the actual child exit. The client view starts
    from the client DSL state at this request, including after rollbacks.
    No input supplies observations, response words or expected outcomes. -/
namespace FormalEVM.IR.Auto.Batch.JournalReplay
open World World.Execution ServiceReplay Proof

structure Dialogue (σ : Type) where
  sample : Sample
  child : Observation
  method : DSL.Method
  context : DSL.Context
  plan : DSL.Plan
  query : DSL.Signature
  state : σ

variable {σ : Type}

def Dialogue.parent (r : Dialogue σ) := r.sample.frame
def Dialogue.tx (r : Dialogue σ) := r.sample.tx

private def verifiedExit (q : Sample) : Bool :=
  q.receipt.result.exit != .exception ||
    QueryBudget.verified q.entry q.frame q.receipt.result q.receipt.children q.receipt.writes

def Dialogue.valid (m : ProjectReplay.Model σ) (client : Address) (r : Dialogue σ) :=
  let routes := m.methods.map fun d => (EVM.methodID d.header.canonical,d)
  verifiedExit r.sample && r.sample.receipt.result.observed == [r.child] &&
    (r.child.exit != .exception || r.plan.result == .failure .empty) &&
    (r.child.frame.codeAt == client &&
    (r.child.kind == .staticCall &&
    (r.method.execute r.context [(Wire.decode r.query.output r.child.exit).reply] == some r.plan &&
    (checkQueries routes m client r.state r.sample).toOption.isSome)))

/-- A writer may exhaust its budget before even decoding the input. Keep
    that case separate from ABI rejection and executed authorization queries. -/
inductive Visit (σ : Type) where
  | query (row : Dialogue σ)
  | denied (row : Dialogue σ)
  | noCode (row : Dialogue σ) (sample : Sample)
  | malformed (writer : DSL.Bounded.Action) (sample : Sample)
  | exhausted (writer : DSL.Bounded.Action) (sample : Sample)

def Visit.parent : Visit σ → Frame
  | .query r => r.parent
  | .denied r => r.parent
  | .noCode _ q => q.frame
  | .malformed _ q => q.frame
  | .exhausted _ q => q.frame

def rejects (a : DSL.Bounded.Action) (q : Sample) : Bool :=
  let r := q.receipt
  (StaticQueries.decode a (q.frame.data.drop 4)).toOption == some none &&
    EVM.methodID a.abi.canonical == EVM.read 4 q.frame.data &&
    r.result.exit == .reverted [] && r.children.isEmpty && r.result.observed.isEmpty &&
    r.writes.persistent.isEmpty && r.writes.transient.isEmpty &&
    q.entry.ledger.state.logs == r.result.pending.ledger.state.logs

/-- No query or write may have completed. LeafBudget.check_sound recovers
    the executed prefix and verifies that the failing instruction progresses
    on a local gas top-up. The wire head may be incomplete at this point. -/
def exhausted (a : DSL.Bounded.Action) (q : Sample) : Bool :=
  let f := q.frame
  let r := q.receipt
  let o := r.result
  let pre := q.entry.ledger
  let post := o.pending.ledger
  o.exit == .exception && o.gasLeft == 0 && r.children.isEmpty && o.observed.isEmpty &&
    r.writes.persistent.isEmpty && r.writes.transient.isEmpty &&
    f.owner == f.codeAt && f.value == 0 && !f.readOnly &&
    f.data.length ≥ 4 && EVM.methodID a.abi.canonical == EVM.read 4 f.data &&
    pre.state.logs == post.state.logs && pre.state.refund == post.state.refund &&
    pre.balance f.owner == post.balance f.owner && LeafBudget.check q.entry q.frame {}

def Visit.valid (m : ProjectReplay.Model σ) (client : Address) : Visit σ → Bool
  | .query r => r.valid m client
  | .denied r =>
    deniedQuery client r.sample && r.sample.receipt.result.observed == [r.child] &&
      r.method.execute r.context [.reverted] == some r.plan && r.plan.result == .failure .empty
  | .noCode r q =>
    noCodeQuery client q && q.receipt.result.observed == [r.child] &&
      r.child.exit == .returned [] && r.query.output != .unit &&
      r.method.execute r.context [.malformed] == some r.plan && r.plan.result == .failure .empty
  | .malformed a q => rejects a q
  | .exhausted a q => JournalReplay.exhausted a q

/-- Distinguish a successful view from a call to an address without code.
    Reject skipped or nested queries, additional children and observations
    that disagree with the call tree. Compare return types separately:
    neither calldata nor the method ID contains the type of the result. -/
def observe (m : ProjectReplay.Model σ) (client token : Address) (selector view : Nat)
    (acc : List (Visit σ)) (state : σ) (books : LeafReplay.Books) (q : Sample) :
    Except String (List (Visit σ)) := do
  let f := q.frame
  if f.owner != token || f.value != 0 || EVM.read 4 f.data != selector then return acc
  let some i := books.lookup token | throw "missing query caller"
  let some route := i.dispatch.lookup selector | throw "missing caller method"
  if let .writer a := route then
    let args ← StaticQueries.decode a (f.data.drop 4)
    if exhausted a q then return .exhausted a q :: acc
    if args.isNone then
      if !rejects a q then throw "invalid pre-query rejection"
      return .malformed a q :: acc
    if !verifiedExit q then
      throw "unverified writer exception"
  let (method,args) ← match route with
    | .method d => pure (d,decode d.inputs.length (f.data.drop 4))
    | .writer a => do pure (a.method,← StaticQueries.arguments a (f.data.drop 4))
    | .reader _ => throw "reader cannot issue queries"
  let [(.staticCall,.frame j g r [] w)] := q.receipt.children | throw "expected one static view"
  let child : Observation := ⟨.staticCall,g,r.exit,r.gasLeft⟩
  if q.receipt.result.observed != [child] then throw "view observation differs"
  if !g.readOnly || g.sender != token || g.codeAt != g.owner ||
      g.value != 0 || EVM.read 4 g.data != view then throw "unexpected static view"
  if !w.persistent.isEmpty || !w.transient.isEmpty || !r.observed.isEmpty ||
      j.ledger.state.logs != r.pending.ledger.state.logs then throw "view has effects"
  ProjectReplay.checkStorage m state (j.ledger.state.current client)
  ProjectReplay.checkStorage m state (r.pending.ledger.state.current client)
  let ctx : DSL.Context := {sender := f.sender.val,args,static := f.readOnly,
                            read := ServiceState.read i.book}
  let plan ← StaticQueries.execute method ctx f q.receipt.children
  let .call target sig values .abi .closed reply :: _ := plan.trace
    | throw "missing query in caller plan"
  let [endpoint] := m.methods.filter (fun d => EVM.methodID d.header.canonical == view)
    | throw "ambiguous client view"
  let h := endpoint.header
  if !h.view || h.canonical != sig.canonical ||
      h.outputs.map (·.abi) != (if sig.output == .unit then [] else [sig.output.abi]) then
    throw "query ABI differs"
  let some data := Wire.arguments sig.inputs values | throw "invalid query arguments"
  if target != g.owner.val || g.data != EVM.write 4 view ++ data then throw "query request differs"
  let row : Dialogue σ := ⟨q,child,method,ctx,plan,sig,state⟩
  if g.owner != client then
    if let some provider := books.lookup g.owner then
      if !deniedQuery client q || !provider.model.program.staticMiss g ||
          reply != .reverted || plan.result != .failure .empty then
        throw "expected isolated ABI rejection"
      return .denied row :: acc
    if !noCodeQuery client q || reply != .malformed || plan.result != .failure .empty then
      throw "expected rejection on empty ABI response"
    return .noCode row q :: acc
  if r.exit == .exception then
    if reply != .reverted || plan.result != .failure .empty then throw "unhandled exhausted query"
    checkQueries (m.methods.map fun d => (EVM.methodID d.header.canonical,d)) m client state q
    return .query row :: acc
  let .returned n := reply | throw "expected successful query"
  if r.exit != .returned (if sig.output == .unit then [] else EVM.write 32 n) then
    throw "query response differs"
  return .query row :: acc

abbrev Models := List ProjectReplay.Transaction → List LeafReplay.Model

def collect (m : ProjectReplay.Model σ) (models : Models) (a : Deployment)
    (samples : List Sample) (token : Address) (selector view : Nat) :
    Except String (List (Visit σ)) := do
  let steps ← checkedTrace m models a samples
  let rows ← observeAll steps (observe m a.client.target token selector view) []
  return rows.reverse

/-- Collecting the dialogues already requires a successful audit of the
    whole history, including roots outside the selected method. -/
theorem collect_audited {m : ProjectReplay.Model σ} {models a samples token selector view rows}
    (ok : (collect m models a samples token selector view).toOption = some rows) :
    auditSamples m models a samples = none := by
  cases h : checkedTrace m models a samples with
  | error e => simp [collect, h, bind, Except.bind, Except.toOption] at ok
  | ok _ => simp [auditSamples, h]

def selected (token : Address) (selector : Nat) (samples : List Sample) :=
  (visits (samples.map Sample.record)).filter fun f =>
    f.owner == token && f.value == 0 && EVM.read 4 f.data == selector

def checkDialogues (m : ProjectReplay.Model σ) (models : Models)
    (d : Option Deployment) (xs : List ServiceReplay.Request) (token : Address)
    (selector view count : Nat) : Bool :=
  d.any fun a => (play a.entry xs).any fun p =>
    (collect m models a p.1 token selector view).toOption.any fun rows =>
      rows.length == count && rows.map (·.parent) == selected token selector p.1 &&
        rows.all (Visit.valid m a.client.target)

/-- Every visit to the selected method, including nested observations, must
    be accounted for in order. A nested visit outside this profile prevents
    certification. This result concerns exactly the supplied request list. -/
def Dialogues (m : ProjectReplay.Model σ) (models : Models)
    (d : Option Deployment) (xs : List ServiceReplay.Request) (token : Address)
    (selector view count : Nat) : Prop :=
  ∃ a samples k rows, d = some a ∧ play a.entry xs = some (samples,k) ∧
    driveJournal a.entry xs = some (samples.map Sample.record,k) ∧
    (collect m models a samples token selector view).toOption = some rows ∧
    rows.length = count ∧ rows.map (·.parent) = selected token selector samples ∧
    ∀ r ∈ rows, r.valid m a.client.target = true

theorem dialogues {m : ProjectReplay.Model σ} {models d xs token selector view count}
    (ok : checkDialogues m models d xs token selector view count = true) :
    Dialogues m models d xs token selector view count := by
  unfold checkDialogues at ok
  obtain _ | a := d
  · contradiction
  simp only [Option.any_some] at ok
  cases h : play a.entry xs with
  | none => rw [h] at ok; contradiction
  | some p =>
    obtain ⟨samples,k⟩ := p
    simp only [h,Option.any_some] at ok
    cases c : (collect m models a samples token selector view).toOption with
    | none => rw [c] at ok; contradiction
    | some rows =>
      simp only [c,Option.any_some,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
      have played := (play_erase a.entry xs).symm
      rw [h] at played
      exact ⟨a,samples,k,rows,rfl,h,played,c,ok.1.1,ok.1.2,ok.2⟩

end FormalEVM.IR.Auto.Batch.JournalReplay

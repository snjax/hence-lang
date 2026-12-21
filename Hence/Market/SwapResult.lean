import Hence.IR.Auto.ServiceReadResult
import Hence.Market.SwapProgress

/-! Bind a successful swap to the program selected by the original frame.
    The same replies give both the observed child calls (including their
    subtrees) and the DSL result. The final event follows the child logs. -/
namespace Hence.Market.Replay
open IR IR.Auto DSL.Exchange.Full World World.Execution
open ServiceRouteSource (Reads)
open ServicePaymentResult (Payments)

set_option maxRecDepth 16000
set_option maxHeartbeats 500000
attribute [local irreducible] run project

def SwapResult (actions : List Nat) (p : DSL.Service.Program)
    (j : State) (f : Frame) (s : DSL.State) (o : Outcome) : Prop :=
  ∃ readRs readTr observations paidRs calls logs words name sold bought,
    let args := [f.sender.val,sold,bought]
    let ev := ServiceCompletion.event actions imports name
    let selected := ServiceRoute.route p (Pure.input f)
    Reads f.owner readRs readTr observations ∧
    readTr.all (ServiceReadResult.acknowledged (ServiceReadResult.signatures imports)) = true ∧
    Payments f.owner observations paidRs calls o.observed logs ∧
    ServiceCompletion.declaration ev name = true ∧
    o.exit = .returned (words.flatMap (EVM.write 32)) ∧
    o.pending.ledger.state.logs = logs ++ [encodeLog f.owner ⟨ev,args⟩] ∧
    p.admits selected.1 (Exchange.ambient j f)
      {sender := f.sender.val, args := selected.2, read := s, static := f.readOnly}
      (readRs ++ paidRs) ⟨.success words,readTr ++ calls ++ [.log name args]⟩ s

variable {actions : List Nat} {boot body : EVM.Bytes} {base total : Nat} {w : Witness}
  {p : DSL.Service.Program} {j : State} {f : Frame} {o : Outcome}
  {live : LP.Scope} {st : DSL.State}

theorem SwapResult.returned (h : SwapResult actions p j f st o) :
    ∃ rs words tr, p.admits (ServiceRoute.route p (Pure.input f)).1 (Exchange.ambient j f)
      {sender := f.sender.val, args := (ServiceRoute.route p (Pure.input f)).2, read := st, static := f.readOnly}
      rs ⟨.success words,tr⟩ st ∧ o.exit = .returned (words.flatMap (EVM.write 32)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,exit,_,model⟩ := h
  exact ⟨_,_,_,model,exit⟩

theorem SwapResult.blocked (h : SwapResult actions p j f st o) :
    ∀ v ∈ o.observed, Gate.Blocked f.owner v := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,reads,_,paid,_⟩ := h
  obtain ⟨_,eq,safe⟩ := paid.blocked
  rw [eq]
  intro v mem
  exact (List.mem_append.mp mem).elim (reads.blocked v) (safe v)

/-- The read prefix and the continuation share the same boundary in the
    observation list. Their DSL traces join at precisely that boundary. -/
private theorem ofReceipt {q : Process} {post}
    {readRs : List DSL.Service.Answer} {readTr : List DSL.Service.Effect}
    (receipt : ServiceSettlement.Receipt actions imports q o post)
    (snap : snapshot q = snapshot (start j f))
    (reads : Reads f.owner readRs readTr q.observations)
    (ack : readTr.all (ServiceReadResult.acknowledged (ServiceReadResult.signatures imports)) = true)
    (admitted : ∀ rs trace words, post rs trace words →
      let selected := ServiceRoute.route p (Pure.input f)
      p.admits selected.1 (Exchange.ambient j f)
        {sender := f.sender.val, args := selected.2, read := st, static := f.readOnly}
        (readRs ++ rs) ⟨.success words,trace readTr⟩ st) :
    SwapResult actions p j f st o := by
  obtain ⟨_,_,rs,calls,logs,words,name,sold,bought,pay,decl,exit,last,model⟩ := receipt
  have owner : q.env.owner = f.owner := Fin.ext (congrArg Snapshot.owner snap)
  have sender : q.env.sender.val = f.sender.val := congrArg Snapshot.caller snap
  have result := admitted _ _ _ model
  rw [owner] at pay
  rw [owner,sender] at last
  rw [sender] at result
  exact ⟨readRs,readTr,_,rs,calls,logs,words,name,sold,bought,reads,ack,pay,decl,exit,last,result⟩

/-- All direct entries, including receive. -/
theorem Checked.directResult (h : Checked actions boot body base total w)
    {call : ServiceTradeEntry.Call}
    (src : DSL.Service.Translation actions imports p) (sel : ServiceTradeEntry.Selected w.trades call f)
    (img : j.ledger.code f.codeAt = body) (native : World.Calls.precompile f.codeAt = false)
    (owner : f.codeAt = f.owner) (cash : j.ledger.balance f.owner < EVM.modulus)
    (value : f.value ≤ j.ledger.balance f.owner)
    (valid : DSL.Exchange.Valid st) (rep : Exchange.Represents live (project j f.owner) st)
    (clean : DSL.Ambient.Clean st) (ran : run j f = some o) (ok : o.exit.success = true) :
    (project o.pending f.owner).current = (project j f.owner).current ∧
    o.pending.ledger.state.transient f.owner 0 = 0 ∧ SwapResult actions p j f st o := by
  obtain ⟨same,free⟩ := h.directPreserved src sel img native owner cash value valid rep ran ok
  refine ⟨same,free,?_⟩
  let token : World.Address := ⟨DSL.Exchange.token st,valid.metadata.token⟩
  obtain ⟨_,_,_,finish⟩ := h.swap (token := token) src sel img native rep.token owner cash value
  obtain ⟨args,_,_,writable,g,_,priced⟩ := finish ran ok
  obtain ⟨q,n,_,ready,_,locked,_,_,_,done⟩ := priced
  have receipt := done st rfl
  unfold ServiceTradeHistory.Executed at receipt
  obtain ⟨logs,obs,extend⟩ := locked
  have reads := extend Reads.nil
  rw [List.append_nil] at reads
  change q.observations = logs at obs
  rw [← obs] at reads
  refine ofReceipt receipt ready.snap reads rfl ?_
  intro rs trace words model
  have selected : ServiceRoute.route p (Pure.input f) = _ := args.resolved
  dsimp only
  rw [selected,writable]
  exact model.2 clean valid

private theorem answers_append (r : ServiceRoutes.Hop) (peer : Nat) (qs rs : List DSL.Service.Answer) :
    ServiceRouteSource.answers r peer (qs ++ rs) = ServiceRouteSource.answers r peer qs ++ rs := by
  unfold ServiceRouteSource.answers
  split <;> rfl

/-- Routed entries may add a registry lookup or another pool's price read. -/
theorem Checked.routedResultPost (h : Checked actions boot body base total w)
    (src : DSL.Service.Translation actions imports p) (r : ServiceRoutes.Hop) (mem : r ∈ w.hops)
    (img : j.ledger.code f.codeAt = body) (native : World.Calls.precompile f.codeAt = false)
    (hit : Region.sig (Pure.input f) = ServiceRoute.tag r.endpoint)
    (owner : f.codeAt = f.owner) (cash : j.ledger.balance f.owner < EVM.modulus)
    (valid : DSL.Exchange.Valid st) (rep : Exchange.Represents live (project j f.owner) st)
    (clean : DSL.Ambient.Clean st) (ran : run j f = some o) (ok : o.exit.success = true) :
    (project o.pending f.owner).current = (project j f.owner).current ∧
    o.pending.ledger.state.transient f.owner 0 = 0 ∧ SwapResult actions p j f st o := by
  obtain ⟨same,free⟩ := h.routedPreserved src r mem img native hit owner cash valid rep ran ok
  refine ⟨same,free,?_⟩
  let token : World.Address := ⟨DSL.Exchange.token st,valid.metadata.token⟩
  let factory : World.Address := ⟨DSL.Exchange.factory st,valid.metadata.factory⟩
  obtain ⟨_,writable,args,b,peer,_,ready,finish⟩ :=
    h.routedResult src r mem j f token factory img native hit owner cash rep.token
      (fun _ => rep.factory) ran ok
  obtain ⟨q,_,_,_,_,_,_,_,snap,_,_,done,seen⟩ := finish
  have slot : ServiceRouteSource.sameFactory j f r st := fun _ => rep.factory.symm
  refine ofReceipt (done st slot rfl).2 (snap.trans ready.snap) (seen st slot) ?_ ?_
  · unfold ServiceRouteSource.history
    split <;> cases r.exact <;> rfl
  intro rs trace words model
  have admitted := model.2 clean valid
  have selected : ServiceRoute.route p (Pure.input f) = _ := args.resolved
  dsimp only
  rw [selected,writable]
  rw [answers_append,ready.snap] at admitted
  rw [ready.snap]
  exact admitted

end Hence.Market.Replay

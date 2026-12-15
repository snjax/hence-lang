import FormalEVM.Market.Replay

/-! Successful swaps preserve the pool's persistent cells and release its
    transient lock. Child effects on other accounts are unrestricted. -/
namespace FormalEVM.Market.Replay
open IR IR.Auto DSL.Exchange.Full World.Execution

variable {actions : List Nat} {boot body : EVM.Bytes} {base total : Nat} {w : Witness}
  {p : DSL.Service.Program} {j : State} {f : World.Frame} {o : Outcome}
  {live : LP.Scope} {st : DSL.State}

/-- Both paths enter settlement with the ledger of the acquired frame.
    The journal may already include warm keys from the external reads. -/
private theorem preserved {q : Process} {post}
    (receipt : ServiceSettlement.Receipt actions imports q o post)
    (owner : q.env.owner = f.owner)
    (book : q.journal.ledger = (writeTransient j f.owner 0 1).ledger) :
    (project o.pending f.owner).current = (project j f.owner).current ∧
    o.pending.ledger.state.transient f.owner 0 = 0 := by
  obtain ⟨same,free,_⟩ := receipt
  rw [owner] at same free
  refine ⟨same.trans ?_,free⟩
  rw [project,book]
  rfl

/-- Covers the empty-calldata call as well as all named direct entries. -/
theorem Checked.directPreserved (h : Checked actions boot body base total w)
    {call : ServiceTradeEntry.Call}
    (src : DSL.Service.Translation actions imports p) (sel : ServiceTradeEntry.Selected w.trades call f)
    (img : j.ledger.code f.codeAt = body) (native : World.Calls.precompile f.codeAt = false)
    (owner : f.codeAt = f.owner) (cash : j.ledger.balance f.owner < EVM.modulus)
    (value : f.value ≤ j.ledger.balance f.owner)
    (valid : DSL.Exchange.Valid st) (rep : Exchange.Represents live (project j f.owner) st)
    (ran : run j f = some o) (ok : o.exit.success = true) :
    (project o.pending f.owner).current = (project j f.owner).current ∧
    o.pending.ledger.state.transient f.owner 0 = 0 := by
  let token : World.Address := ⟨DSL.Exchange.token st,valid.metadata.token⟩
  obtain ⟨_,_,_,finish⟩ := h.swap (token := token) src sel img native rep.token owner cash value
  obtain ⟨_,_,_,_,_,_,priced⟩ := finish ran ok
  obtain ⟨q,_,_,ready,_,_,_,_,_,done⟩ := priced
  have result := done st rfl
  unfold ServiceTradeHistory.Executed at result
  refine preserved result ?_ ?_
  · rw [ready.frame]; rfl
  · obtain ⟨b,answer,_,advance⟩ := ready.receipt
    obtain ⟨_,_,_,_,back⟩ := answer.receipt
    rw [advance]
    exact back.ledger

/-- A registry lookup and a peer quote, when present, preserve the same ledger. -/
theorem Checked.routedPreserved (h : Checked actions boot body base total w)
    (src : DSL.Service.Translation actions imports p) (r : ServiceRoutes.Hop) (mem : r ∈ w.hops)
    (img : j.ledger.code f.codeAt = body) (native : World.Calls.precompile f.codeAt = false)
    (hit : Region.sig (World.Pure.input f) = ServiceRoute.tag r.endpoint)
    (owner : f.codeAt = f.owner) (cash : j.ledger.balance f.owner < EVM.modulus)
    (valid : DSL.Exchange.Valid st) (rep : Exchange.Represents live (project j f.owner) st)
    (ran : run j f = some o) (ok : o.exit.success = true) :
    (project o.pending f.owner).current = (project j f.owner).current ∧
    o.pending.ledger.state.transient f.owner 0 = 0 := by
  let token : World.Address := ⟨DSL.Exchange.token st,valid.metadata.token⟩
  let factory : World.Address := ⟨DSL.Exchange.factory st,valid.metadata.factory⟩
  obtain ⟨_,_,_,b,_,_,ready,finish⟩ :=
    h.routedResult src r mem j f token factory img native hit owner cash rep.token
      (fun _ => rep.factory) ran ok
  obtain ⟨q,_,_,_,_,_,_,_,snap,book,_,done,_⟩ := finish
  refine preserved (done st (fun _ => rep.factory.symm) rfl).2 ?_ (book.trans ready.ledger)
  exact Fin.ext (congrArg Snapshot.owner (snap.trans ready.snap))

end FormalEVM.Market.Replay

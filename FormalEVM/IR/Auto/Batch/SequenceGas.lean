import FormalEVM.IR.Auto.Batch.MoveEstimates

/-! Funding for locked local sequences. The byte-level trace includes all
branches, including ABI rejections and typed reverts. A call boundary needs
a different tariff, so only terminal frontiers receive a price here. -/
namespace FormalEVM.IR.Auto.Batch.Timed.Calls
open EVM World.Execution DSL.Fixed FrameProof
open FrameProof.Remote (Point payment)
open FrameProof.Remote.Sequence (Trace)
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

variable {σ : Type} {j : State} {f : World.Frame} {tr : Trace} {q : Process}
  {Q : Remote.Postcondition σ} {prog : DSL.Fixed.Flow (DSL.Fixed.Result σ)}

private def terminalOnly : Trace → Bool
  | .done | .reply | .revert | .reason => true
  | _ => false

def priceSequence (p : Bucket.Plan) (h : Header) (tr : Trace) : Option MoveEstimate :=
  if tr.frontier.all terminalOnly then
    tr.localLimit.map fun n => ⟨h.canonical, n+104, frameEstimate p h (n+104)⟩
  else none

private theorem paidTerminal (ready : Remote.Ready j f true)
    (closed : tr.frontier.all terminalOnly = true)
    (edge : tr.AtEdge j f Q prog q) {gas : Nat} (enough : 104 ≤ gas) :
    ∃ o, payment j q gas = some o ∧ o.exit ≠ .exception := by
  obtain ⟨e,mem,pc,xs,ws,t,ok,model,pt,_⟩ := edge
  have live := List.all_eq_true.mp closed e mem
  unfold Remote.Sequence.Models at model
  cases e <;> try contradiction
  case done =>
    cases prog <;> try contradiction
    simp only [Trace.check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [Trace.eval] at model
    split at model <;> try contradiction
    next room =>
      rw [pt.billDone j ready ⟨ok.1,ok.2.1,ok.2.2.1⟩ (.stop ok.2.2.2) room, Remote.debit, ite_eq_right (by omega)]
      exact ⟨_,rfl,by simp⟩
  case reply =>
    rcases xs with _|⟨off,_|⟨len,xs⟩⟩ <;> try contradiction
    rcases ws with _|⟨v,ws⟩ <;> try contradiction
    cases prog <;> try contradiction
    simp only [Trace.check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [Trace.eval] at model
    split at model <;> try contradiction
    next h =>
      obtain ⟨rfl,rfl,room⟩ := h
      rw [pt.billDone j ready ⟨ok.1,ok.2.1,ok.2.2.1⟩ (.word ok.2.2.2) (by simp; omega),
          Remote.debit, ite_eq_right (by omega)]
      exact ⟨_,rfl,by simp⟩
  case revert =>
    simp only [Trace.check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [Trace.eval] at model
    rw [pt.billRevert j ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2⟩ model.1, Remote.debit, ite_eq_right (by omega)]
    exact ⟨_,rfl,by simp⟩
  case reason =>
    rcases xs with _|⟨off,_|⟨len,xs⟩⟩ <;> try contradiction
    cases prog <;> try contradiction
    simp only [Trace.check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [Trace.eval] at model
    unfold payment
    rw [halt (halt_pure (Remote.Sequence.explainStep (pt.fund gas) ok model.1 model.2) (Nat.zero_le _)) j]
    exact ⟨_,rfl,by simp [World.Execution.close]⟩

variable {c : Bytes} {p : Bucket.Plan} {rows : List FixedEntry.Row}
    {pre : σ → Storage.State → Prop} {encode : σ → List Nat}

def SequenceFunded (c : Bytes) (p : Bucket.Plan) (pre : σ → Storage.State → Prop)
    (encode : σ → List Nat) (d : Endpoint σ) (tr : Trace) :=
  ∀ {j : State} {f : World.Frame} {a : σ} {b : MoveEstimate},
    j.ledger.code f.codeAt = c → World.Calls.precompile f.codeAt = false →
    Region.sig (World.Pure.input f) = FixedEntry.tag d.header →
    Region.allowed d.header.size (World.Pure.input f) →
    Remote.Ready j f true → pre a (project j f.owner) →
    priceSequence p d.header tr = some b → ∀ gas, b.frame ≤ gas →
    ∃ o, World.Execution.run j {f with gas} = some o ∧ o.exit ≠ .exception ∧ Remote.Sequence.Handles j f
      (Remote.Sequence.Agrees encode d.header (project j f.owner)) j [] (Remote.program d a j f) (some o)

theorem sequenceSchedule {labels tags indices : List Nat} {ts : List Trace} {ds : List (Endpoint σ)}
    (ok : FixedEntry.Checked c p (ds.map Endpoint.header) rows)
    (scan : jumpdests c = labels)
    (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (bytes : verifyWith Remote.Sequence.check c p labels (pick ds indices) (pick tags indices) ts = true)
    (proofs : obligations (Remote.Sequence.Semantics pre encode) (pick ds indices) ts) :
    obligations (SequenceFunded c p pre encode) (pick ds indices) ts := by
  apply certifyRows (bySize Remote.Sequence.check) ok scan wire bytes proofs
  intro d tag t h m s id checked imp j f a b img native hit allow ready rep price gas high
  have linked := Remote.Sequence.link h m s id imp.1 checked imp.2
  have receipt := (linked.2 j f a img native (ready.gated rfl) hit rep).2
    (fun bad => bad ready.free)
  rw [ite_eq_left allow] at receipt
  have model := imp.2 j f a _ rfl rep
  change Remote.Sequence.check c p labels tag d.header.size t = true at checked
  simp only [Remote.Sequence.check,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨meth,member,⟨⟨eq,gate⟩,lock⟩,valid⟩ := checked
  have route := dispatch h img ready.free member gate (hit.trans (id.trans eq.symm)) allow
  unfold priceSequence at price
  split at price <;> try contradiction
  rename_i closed
  obtain ⟨cap,computed,rfl⟩ := Option.map_eq_some_iff.mp price
  simp only [frameEstimate_eq hit allow,imp.1,Bool.false_eq_true,↓reduceIte] at high
  rw [←img] at lock
  let start := Gate.acquire (proc f ⟨Bucket.body meth.pc d.header.size,[],[]⟩ j 0)
  have pt : Point j f true (Bucket.body meth.pc d.header.size+4) [] [] (project j f.owner) start :=
    ⟨rfl,rfl,(congrArg (·.ledger) (patch_project (writeTransient j f.owner 0 1) f.owner)).symm,rfl,rfl⟩
  obtain ⟨q,⟨g,n,le,cap',_,_,invoice⟩,edge⟩ :=
    t.segment (entry:=j) ready (by rw [img,s];exact valid) model computed start pt (fun bad => by contradiction)
  have execute : World.Execution.run j {f with gas} = payment j q (gas - (FixedEntry.fee p f d.header + 0) - 105 - g) := by
    change (fun gas => World.Execution.run j {f with gas}) gas = _
    unfold start at invoice
    rw [Remote.invoice route native,Remote.acquireBill (acquireOf lock) (ready.writable rfl),invoice,
      Remote.debit,ite_eq_right (by omega),Remote.debit,ite_eq_right (by omega),Remote.debit,ite_eq_right (by omega)]
  obtain ⟨o,ran,good⟩ := paidTerminal ready closed edge
    (gas:=gas - (FixedEntry.fee p f d.header + 0) - 105 - g) (by omega)
  have post := receipt.receipt gas
  rw [execute,ran] at post
  exact ⟨o,execute.trans ran,good,post⟩

end FormalEVM.IR.Auto.Batch.Timed.Calls

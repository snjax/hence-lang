import FormalEVM.Upgrade.Third.Book
import FormalEVM.Upgrade.Proxy.Isolation

namespace FormalEVM.Upgrade.Third
open World World.Calls World.Execution World.Examples.Quota
open Proxy (Addresses Destinations vacant)
set_option maxRecDepth 5000

private theorem seen {image : Bytes} (d : Addresses) (j : State) (f : Frame) :
    let obs := (Proxy.expectedCode d j f image).observed
    obs.length ≤ 1 ∧ ∀ o ∈ obs, o.kind = .delegateCall := by
  unfold Proxy.expectedCode
  split
  · simp
  split
  · unfold Proxy.denied; split <;> simp
  dsimp only
  cases (Proxy.executeCode d j f image).1 with
  | done fail data left =>
    cases fail <;> simp only [Proxy.settled,Proxy.accepted,Proxy.denied] <;> split <;> simp [Proxy.seen]
  | _ => simp only [Proxy.settled,Proxy.denied]; split <;> simp [Proxy.seen]

/-- Each successful outer receipt has one decoded request, implements its
    source transition, and has the exact bytes computed from replay. A
    failed frame preserves the checkpoint including the version flags.
    The inspection tree covers both cases and all their nested frames. -/
structure Audited (d : Addresses) (addr creator : Address) (j : State) (z : Book)
    (f : Frame) (a : Outcome) (t : Book) : Prop where
  target : f.owner = addr ∧ f.codeAt = addr
  replay : t = z.after f a
  entries : a.observed.length ≤ 1 ∧ ∀ o ∈ a.observed, o.kind = .delegateCall
  inspected : Watched (Proxy.Snapshot d j f) j (start j f) a
  rollback : a.exit.success = false → a.pending = j ∧ t = z
  accepted : a.exit.success = true →
    ∃ r s b, Hits r (Pure.input f) ∧ z.allows creator f r ∧
      z.Models s b ∧ Represents (project j addr) (encode b s) ∧
      Source s b (Pure.input f) (Execution.context j f) r ∧
      a.exit = .returned (z.output f r) ∧
      ∀ q, Hits q (Pure.input f) → r = q
  foreign : ∀ u, u ≠ addr → a.pending.ledger.state.current u = j.ledger.state.current u

variable {d : Addresses} {addr creator : Address} {j final : State} {f : Frame} {z last : Book}
  {a : Outcome} {calls : List Invocation} {receipts : List Outcome}

theorem Accounted.one (h : Accounted d addr creator j z)
    (target : f.owner = addr ∧ f.codeAt = addr) :
    ∃ a t, Execution.run j f = some a ∧ Audited d addr creator j z f a t ∧
      Accounted d addr creator a.pending t := by
  obtain ⟨rfl,active⟩ := target
  obtain ⟨s,b,ready,m⟩ := h.ready active
  have trace := ready.run
  refine ⟨_,_,trace,?_,h.advance active trace⟩
  refine ⟨⟨rfl,active⟩,rfl,seen (image := imageFor s) d j f,Proxy.isolated (by rw [active,h.proxy]) trace rfl,
    fun no => ⟨ready.rollback trace no,Book.failed z f no⟩,?_,
    (ready.unchanged trace).2.2.2.2.2.2⟩
  intro ok
  obtain ⟨r,_,done,_,ret⟩ := ready.applied trace ok
  exact ⟨r,s,b,done.hit,(m.permits ready.valid j f _).mp done.allowed,m,ready.represents,
    done.source,ret.trans (by rw [m.answer]),fun _ hit => Third.unique done.hit hit⟩

abbrev Audit (d : Addresses) (addr creator : Address) :=
  Explains (Accounted d addr creator) (Audited d addr creator)

theorem Audit.replayed (h : Audit d addr creator calls j z receipts final last) :
    last = z.replay calls receipts ∧ receipts.length = calls.length := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ _ _ proof _ ih =>
    rw [proof.replay] at ih
    exact ⟨ih.1,congrArg Nat.succ ih.2⟩

theorem Accounted.series (h : Accounted d addr creator j z)
    (target : ∀ i ∈ calls, i.frame.owner = addr ∧ i.frame.codeAt = addr) :
    ∃ receipts final, Execution.series calls j = some (receipts,final) ∧
      receipts.length = calls.length ∧
      Audit d addr creator calls j z receipts final (z.replay calls receipts) ∧
      Accounted d addr creator final (z.replay calls receipts) := by
  obtain ⟨out,post,book,trace,proof,bound⟩ := explainSeries
    (allowed := fun f => f.owner = addr ∧ f.codeAt = addr) Accounted.opening Accounted.one h target
  obtain ⟨rfl,len⟩ := Audit.replayed proof
  exact ⟨out,post,trace,len,proof,bound⟩

/-- Look up a position by splitting the actual call list. This preserves
    repeated byte-identical requests and even repeated receipts. -/
theorem Audit.atCall {pre post : List Invocation} {i : Invocation}
    (h : Audit d addr creator (pre ++ i :: post) j z receipts final last) :
    ∃ head a tail prior, receipts = head ++ a :: tail ∧ head.length = pre.length ∧
      Execution.series pre j = some (head,prior) ∧
      Accounted d addr creator (i.enter prior) (z.replay pre head) ∧
      Execution.run (i.enter prior) i.frame = some a ∧
      Audited d addr creator (i.enter prior) (z.replay pre head) i.frame a
        ((z.replay pre head).after i.frame a) ∧
      Accounted d addr creator a.pending ((z.replay pre head).after i.frame a) := by
  induction pre generalizing j z receipts with
  | nil =>
    cases h with
    | cons _ entry trace proof tail =>
      refine ⟨[],_,_,j,rfl,rfl,rfl,entry,trace,?_,?_⟩
      · exact proof.replay ▸ proof
      · cases tail with
        | nil before | cons before => exact proof.replay ▸ before
  | cons x xs ih =>
    cases h with
    | cons _ _ trace proof tail =>
      obtain ⟨head,a,rs,prior,rfl,len,run,rest⟩ := ih tail
      refine ⟨_ :: head,a,rs,prior,rfl,congrArg Nat.succ len,?_,?_⟩
      · simp [Execution.series,trace,run]
      · rw [proof.replay] at rest
        exact rest

/-- The complete series starts with actual creation execution, admits all
    gas limits and inputs at the proxy, and composes both upgrades and
    every V1 assignment and V2/V3 debit. No successful upgrade is assumed. -/
theorem audit (d : Addresses) (creator addr : Address) (l : Ledger Accounts)
    (distinct : Destinations d addr)
    (vacant1 : vacant l d.first) (vacant2 : vacant l d.second) (vacantProxy : vacant l addr)
    (calls : List Invocation)
    (target : ∀ i ∈ calls, i.frame.owner = addr ∧ i.frame.codeAt = addr) :
    ∃ j receipts final, Third.launch d creator addr l = some j ∧
      Execution.series calls j = some (receipts,final) ∧ receipts.length = calls.length ∧
      Audit d addr creator calls j {} receipts final (Book.replay {} calls receipts) ∧
      Accounted d addr creator final (Book.replay {} calls receipts) := by
  obtain ⟨j,deploy,live,rep,_⟩ := launched d creator addr l distinct vacant1 vacant2 vacantProxy
  have first : Accounted d addr creator j {} :=
    ⟨live.toLinked,live.originals,genesis creator,false,
      ⟨created creator,by simp⟩,rep,Book.initial creator⟩
  obtain ⟨out,post,proof⟩ := first.series target
  exact ⟨j,out,post,deploy,proof⟩

end FormalEVM.Upgrade.Third

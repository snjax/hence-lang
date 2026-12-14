import FormalEVM.Upgrade.Proxy.Creation
import FormalEVM.Upgrade.Proxy.Access

namespace FormalEVM.Upgrade.Proxy
open World World.Calls World.Execution World.Examples.Quota
set_option maxRecDepth 5000

variable {d : Addresses} {j : State} {f : Frame} {creator addr : Address} {s : DSL.State}
  {m : Method} {a : Outcome}

theorem returnedCode {image : Bytes} (paid : prepareFee j f + fee d j f ≤ f.gas) (depth : j.depth < 1024)
    {bs : Bytes} {left : Nat} {post : EVM.Storage.State}
    (body : executeCode d j f image = (.done false bs left,post))
    (gas : 20 ≤ reserve d j f + left) :
    (expectedCode d j f image).pending = committed d j f post ∧
    (expectedCode d j f image).exit = .returned bs := by
  rw [expectedCode,ite_eq_right (Nat.not_lt.mpr paid),ite_eq_right (Nat.not_le.mpr depth),body]
  simp only [settled,accepted,ite_eq_right (Nat.not_lt.mpr gas)]
  exact ⟨trivial,trivial⟩

private theorem returned (paid : prepareFee j f + fee d j f ≤ f.gas) (depth : j.depth < 1024)
    {bs : Bytes} {left : Nat} {post : EVM.Storage.State}
    (body : execute d j f s = (.done false bs left,post))
    (gas : 20 ≤ reserve d j f + left) :
    (expected d j f s).pending = committed d j f post ∧
    (expected d j f s).exit = .returned bs :=
  returnedCode (image := implementation s) paid depth body gas

/-- Completeness from raw input. Every successful execution is justified
    by one decoded method, with exactly its output and allowed update. -/
theorem Ready.applied (h : Ready d j f creator s) (trace : Execution.run j f = some a)
    (ok : a.exit.success = true) :
    ∃ m post, Applied creator s (Pure.input f) (Execution.context j f)
      (localState j f) m post ∧ a.pending = committed d j f post ∧
      a.exit = .returned (payload m (answer s (Pure.input f) m)) := by
  rw [h.result trace] at ok ⊢
  obtain ⟨paid,depth,bs,left,body,gas⟩ := (success _ _ _ _).mp ok
  by_cases bad : ∀ m, ¬Matches m (Pure.input f)
  · obtain ⟨_,rejected⟩ := h.malformed bad
    rw [rejected] at body
    split at body <;> cases body
  obtain ⟨m,hit⟩ := Classical.not_forall.mp bad
  cases h.profile (Classical.byContradiction hit) with
  | deny _ no => exact False.elim ((no _).1 ⟨bs,left,body⟩)
  | @allow need cost post enough done run =>
    have exec : execute d j f s = _ := run (grant d j f)
    rw [exec] at body
    split at body
    next low => contradiction
    next high =>
      rw [ite_eq_right high] at exec
      cases body
      exact ⟨_,_,done,returned paid depth exec gas⟩

theorem stored (d : Addresses) (j : State) (f : Frame) (post : EVM.Storage.State) :
    project (committed d j f post) f.owner = post :=
  project_patch _ _ _

theorem Ready.unchanged (h : Ready d j f creator s) (trace : Execution.run j f = some a) :
    a.pending.ledger.code = j.ledger.code ∧
    a.pending.ledger.nonce = j.ledger.nonce ∧
    a.pending.ledger.balance = j.ledger.balance ∧
    a.pending.ledger.state.original = j.ledger.state.original ∧
    a.pending.ledger.state.transient = j.ledger.state.transient ∧
    a.pending.ledger.state.logs = j.ledger.state.logs ∧
    (∀ account, account ≠ f.owner →
      a.pending.ledger.state.current account = j.ledger.state.current account) := by
  cases ok : a.exit.success with
  | false => rw [h.rollback trace ok]; simp
  | true =>
    obtain ⟨_,post,done,eq,_⟩ := h.applied trace ok
    rw [eq]
    refine ⟨rfl,rfl,rfl,rfl,rfl,done.logs,?_⟩
    intro account diff
    simp [committed,patch,Journal.touch,diff]

theorem Live.ready (h : Live d j f.owner creator) (active : f.codeAt = f.owner) :
    ∃ s, Ready d j f creator s := by
  obtain ⟨s,reach,rep⟩ := h.installed
  exact ⟨s,h.toLinked,active,h.originals,reach,rep⟩

theorem Ready.next (h : Ready d j f creator s) (trace : Execution.run j f = some a) :
    Live d a.pending f.owner creator := by
  obtain ⟨codeEq,_,_,orig,_⟩ := h.unchanged trace
  have linked : Linked d a.pending f.owner :=
    ⟨by rw [codeEq,h.proxy],by rw [codeEq,h.first],by rw [codeEq,h.second],
      h.native,h.native1,h.native2⟩
  refine ⟨linked,?_,by rw [orig]; exact h.originals⟩
  cases ok : a.exit.success with
  | false =>
    rw [h.rollback trace ok]
    exact ⟨_,h.reach,h.represents⟩
  | true =>
    obtain ⟨_,_,done,eq,_⟩ := h.applied trace ok
    rw [eq,stored]
    exact ⟨_,done.reach,done.model⟩

/-- Transaction boundaries allow other accounts to change, including
    calls to either implementation directly. The proxy's persistent state
    and the three pinned code images must be preserved across that gap. -/
inductive History (d : Addresses) (addr creator : Address) : State → Prop where
  | deployed {l : Ledger Accounts} {j : State} (distinct : Destinations d addr) (v1 : vacant l d.first)
      (v2 : vacant l d.second) (proxy : vacant l addr)
      (proof : launch d creator addr l = some j) : History d addr creator j
  | call {j : State} {f : Frame} {a : Outcome} (pre : History d addr creator j)
      (owner : f.owner = addr) (active : f.codeAt = f.owner)
      (trace : Execution.run j f = some a) : History d addr creator a.pending
  | refresh {j k : State} (pre : History d addr creator j)
      (code : Linked d k addr)
      (same : k.ledger.state.current addr = j.ledger.state.current addr)
      (orig : ∀ i, i < EVM.modulus → k.ledger.state.original addr i < EVM.modulus) :
      History d addr creator k

theorem History.live (story : History d addr creator j) : Live d j addr creator := by
  induction story with
  | @deployed l j distinct v1 v2 proxy proof =>
    obtain ⟨_,eq,live,_⟩ := launched d creator addr l distinct v1 v2 proxy
    rw [eq] at proof
    cases Option.some.inj proof
    exact live
  | @call j f a _ owner active trace live =>
    subst addr
    obtain ⟨_,h⟩ := live.ready active
    exact h.next trace
  | refresh _ linked same orig live =>
    exact ⟨linked,live.installed.refresh same,orig⟩

end FormalEVM.Upgrade.Proxy

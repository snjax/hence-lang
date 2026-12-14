import FormalEVM.Upgrade.Third.Proxy

namespace FormalEVM.Upgrade.Third
open World World.Calls World.Execution World.Examples.Quota Proxy
open Creation EVM.Deployment
set_option maxRecDepth 5000

theorem short : Small Third.code :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem deployment (creator : Address) (addr value gas : Nat) (access : AccessList) :
    let intrinsic := base Third.init + accessFee access
    EVM.Deployment.run Third.init creator.val addr value gas access =
      if value = 0 then install gas intrinsic
        (intrinsic + Small.cost Third.code creator.val addr access + deposit Third.code)
        Third.code (installed creator.val addr access)
      else EVM.Deployment.reject gas intrinsic (intrinsic+20) [] :=
  short.deployment creator addr value gas access

abbrev launch := launchCode Third.init Third.code

structure Live (d : Addresses) (j : State) (addr creator : Address) : Prop
    extends Linked d j addr Third.code where
  originals : ∀ k, k < EVM.modulus → j.ledger.state.original addr k < EVM.modulus
  installed : ∃ s b, Valid creator s b ∧ Represents (project j addr) (encode b s)

theorem launched (d : Addresses) (creator addr : Address) (l : Ledger Accounts)
    (h : Destinations d addr)
    (vacant1 : vacant l d.first) (vacant2 : vacant l d.second) (vacantProxy : vacant l addr) :
    ∃ j, Third.launch d creator addr l = some j ∧ Third.Live d j addr creator ∧
      Represents (project j addr) (genesis creator) ∧
      (∀ a, a ≠ addr → a ≠ d.first → a ≠ d.second →
        j.ledger.code a = l.code a ∧ j.ledger.state.current a = l.state.current a) := by
  obtain ⟨j,eq,live,model,others⟩ :=
    launchedCode (initcode := Third.init) short rfl d creator addr l h vacant1 vacant2 vacantProxy
  exact ⟨j,eq,⟨live.toLinked,live.originals,genesis creator,false,
    ⟨created creator,by simp⟩,model⟩,model,others⟩

variable {d : Addresses} {j : State} {f : Frame} {creator addr : Address} {s : DSL.State}
  {a : Outcome} {b : Bool}

theorem Live.ready (h : Third.Live d j f.owner creator) (active : f.codeAt = f.owner) :
    ∃ s b, Ready d j f creator s b := by
  obtain ⟨s,b,valid,rep⟩ := h.installed
  exact ⟨s,b,h.toLinked,active,h.originals,valid,rep⟩

theorem Ready.next (h : Ready d j f creator s b) (trace : Execution.run j f = some a) :
    Third.Live d a.pending f.owner creator := by
  obtain ⟨codeEq,_,_,orig,_⟩ := h.unchanged trace
  have linked : Linked d a.pending f.owner Third.code :=
    ⟨by rw [codeEq,h.proxy],by rw [codeEq,h.first],by rw [codeEq,h.second],
      h.native,h.native1,h.native2⟩
  refine ⟨linked,by rw [orig]; exact h.originals,?_⟩
  cases ok : a.exit.success with
  | false =>
    rw [h.rollback trace ok]
    exact ⟨_,_,h.valid,h.represents⟩
  | true =>
    obtain ⟨_,_,done,eq,_⟩ := h.applied trace ok
    rw [eq,stored]
    exact ⟨_,_,done.valid,done.model⟩

theorem preserved {j k : State} {t : DSL.State}
    (same : k.ledger.state.current addr = j.ledger.state.current addr)
    (rep : Represents (project j addr) t) : Represents (project k addr) t := by
  have eq : (project k addr).current = (project j addr).current := same
  refine ⟨?_,?_⟩
  · intro u hu; rw [eq]; exact rep.valid u hu
  · unfold wordsOf; rw [eq]; exact rep.model

/-- Arbitrary transaction boundaries may reset warmness, refunds and original
    storage, but must preserve the three code images and the proxy's words. -/
inductive History (d : Addresses) (addr creator : Address) : State → Prop where
  | deployed {l : Ledger Accounts} {j : State} (distinct : Destinations d addr) (v1 : vacant l d.first)
      (v2 : vacant l d.second) (proxy : vacant l addr)
      (proof : Third.launch d creator addr l = some j) : History d addr creator j
  | call {j : State} {f : Frame} {a : Outcome} (pre : History d addr creator j)
      (owner : f.owner = addr) (active : f.codeAt = f.owner)
      (trace : Execution.run j f = some a) : History d addr creator a.pending
  | refresh {j k : State} (pre : History d addr creator j)
      (code : Linked d k addr Third.code)
      (same : k.ledger.state.current addr = j.ledger.state.current addr)
      (orig : ∀ i, i < EVM.modulus → k.ledger.state.original addr i < EVM.modulus) :
      History d addr creator k

theorem History.live (story : Third.History d addr creator j) : Third.Live d j addr creator := by
  induction story with
  | @deployed l j distinct v1 v2 proxy proof =>
    obtain ⟨_,eq,live,_⟩ := Third.launched d creator addr l distinct v1 v2 proxy
    rw [eq] at proof
    cases Option.some.inj proof
    exact live
  | @call j f a _ owner active trace live =>
    subst addr
    obtain ⟨_,_,h⟩ := live.ready active
    exact h.next trace
  | refresh _ linked same orig live =>
    obtain ⟨s,b,valid,rep⟩ := live.installed
    exact ⟨linked,orig,s,b,valid,preserved same rep⟩

end FormalEVM.Upgrade.Third

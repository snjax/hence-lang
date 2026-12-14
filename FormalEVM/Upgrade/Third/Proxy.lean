import FormalEVM.Upgrade.Third.Extension
import FormalEVM.Upgrade.Proxy.History

namespace FormalEVM.Upgrade.Third
open World World.Calls World.Execution World.Examples.Quota Proxy
set_option maxRecDepth 5000

structure Ready (d : Addresses) (j : State) (f : Frame) (creator : Address)
    (s : DSL.State) (b : Bool) : Prop extends Linked d j f.owner Third.code where
  active : f.codeAt = f.owner
  originals : ∀ k, k < EVM.modulus → j.ledger.state.original f.owner k < EVM.modulus
  valid : Valid creator s b
  represents : Represents (project j f.owner) (encode b s)

variable {d : Addresses} {j : State} {f : Frame} {creator addr : Address} {s : DSL.State}
  {r : Request} {a : Outcome} {b : Bool}

theorem Ready.env (h : Ready d j f creator s b) : (Execution.context j f).Valid :=
  ⟨f.sender.isLt,f.owner.isLt,h.originals⟩

theorem Ready.rep (h : Ready d j f creator s b) : Represents (localState j f) (encode b s) :=
  ⟨h.represents.valid,h.represents.model⟩

theorem Ready.selected (h : Ready d j f creator s b) :
    (ticket d j f).entry.ledger.code (ticket d j f).child.codeAt = imageFor s ∧
      precompile (ticket d j f).child.codeAt = false := by
  have tag : (localState j f).current 0 = s version :=
    (h.rep.atCell .tag).trans (by cases b <;> rfl)
  have addr : (message d j f).target = if s version = 1 then d.first else d.second := by
    change Fin.ofNat _ (d.word ((localState j f).current 0)) = _
    rw [tag, d.link _ h.valid.versions]
  change j.ledger.code (message d j f).target = _ ∧ precompile (message d j f).target = false
  rw [addr, imageFor]
  split
  · exact ⟨h.first,h.native1⟩
  · exact ⟨h.second,h.native2⟩

theorem Ready.profile (h : Ready d j f creator s b) (hit : Hits r (Pure.input f)) :
    Profile (imageFor s) creator s b (Pure.input f) (Execution.context j f)
      (localState j f) r :=
  Third.profile h.valid h.rep hit h.env

theorem Ready.bounded (h : Ready d j f creator s b) :
    Answer (executeCode d j f (imageFor s)).1 := by
  unfold executeCode
  by_cases bad : ∀ r, ¬Hits r (Pure.input f)
  · obtain ⟨_,run⟩ := Third.malformed bad s (Execution.context j f) (localState j f)
    rw [run]
    split <;> constructor
  obtain ⟨r,hit⟩ := Classical.not_forall.mp bad
  cases h.profile (Classical.byContradiction hit) with
  | readonly _ run => rw [run]; exact .exception
  | revert _ run => rw [run]; split <;> constructor
  | allow _ _ run =>
    rw [run]
    split
    · exact .exception
    · apply Answer.success
      cases r <;> simp [bytes,payload]
      split <;> simp

/-- No gas, static, depth, caller or calldata restriction. -/
theorem Ready.run (h : Ready d j f creator s b) :
    Execution.run j f = some (expectedCode d j f (imageFor s)) :=
  runCode (h.active.symm ▸ h.proxy) (by rw [h.active]; exact h.native)
    h.selected.1 h.selected.2 h.bounded

theorem Ready.refuel (h : Ready d j f creator s b) (gas : Nat) :
    Ready d j {f with gas} creator s b :=
  ⟨h.toLinked,h.active,h.originals,h.valid,h.represents⟩

theorem Ready.available (h : Ready d j f creator s b) (hit : Hits r (Pure.input f)) :
    ∃ need, ∀ gas, (∃ a, Execution.run j {f with gas} = some a ∧ a.exit.success = true) ↔
      Third.Permitted s b (Pure.input f) (Execution.context j f) r ∧
        j.depth < 1024 ∧ need ≤ gas := by
  apply availableCode (image := imageFor s) (fun gas => (h.refuel gas).run)
  cases h.profile hit with
  | allow enough done run => exact .allow enough done.allowed run
  | revert forbidden run =>
    refine .deny forbidden (fun gas => ?_)
    rw [run]
    split <;> simp [Succeeds]
  | readonly forbidden run =>
    refine .deny forbidden (fun gas => ?_)
    rw [run]; simp [Succeeds]

theorem Ready.result (h : Ready d j f creator s b) (trace : Execution.run j f = some a) :
    a = expectedCode d j f (imageFor s) :=
  Option.some.inj (trace.symm.trans h.run)

theorem Ready.rollback (h : Ready d j f creator s b) (trace : Execution.run j f = some a)
    (failed : a.exit.success = false) : a.pending = j := by
  rw [h.result trace] at failed ⊢
  exact rollbackCode failed

theorem Ready.applied (h : Ready d j f creator s b) (trace : Execution.run j f = some a)
    (ok : a.exit.success = true) :
    ∃ r post, Applied creator s b (Pure.input f) (Execution.context j f)
      (localState j f) r post ∧ a.pending = committed d j f post ∧
      a.exit = .returned (bytes s (Pure.input f) r) := by
  rw [h.result trace] at ok ⊢
  obtain ⟨paid,depth,bs,left,body,gas⟩ := (successCode _ _ _ _).mp ok
  unfold executeCode at body
  by_cases bad : ∀ r, ¬Hits r (Pure.input f)
  · obtain ⟨_,rejected⟩ := Third.malformed bad s (Execution.context j f) (localState j f)
    rw [rejected] at body
    split at body <;> cases body
  obtain ⟨r,hit⟩ := Classical.not_forall.mp bad
  cases h.profile (Classical.byContradiction hit) with
  | revert _ run => rw [run] at body; split at body <;> cases body
  | readonly _ run => rw [run] at body; cases body
  | @allow need cost post enough done run =>
    rw [run] at body
    split at body
    next low => contradiction
    next high =>
      have exec := run (grant d j f)
      rw [ite_eq_right high] at exec
      cases body
      exact ⟨_,_,done,returnedCode paid depth exec gas⟩

theorem Ready.unchanged (h : Ready d j f creator s b) (trace : Execution.run j f = some a) :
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

end FormalEVM.Upgrade.Third

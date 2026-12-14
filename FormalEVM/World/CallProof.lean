import FormalEVM.World.Calls
import FormalEVM.World.Dependency

namespace FormalEVM.World.Calls

variable {S O : Type} {p q : Running S O} {t : Ticket S O} {m : Message}

theorem transferable (l : Ledger S) (src dst : Address) {n} (enough : n ≤ l.balance src) :
    let paid := l.transfer src dst n
    paid.balance src + paid.balance dst = l.balance src + l.balance dst ∧
    ∀ a, a ≠ src → a ≠ dst → paid.balance a = l.balance a := by
  unfold Ledger.transfer
  split
  · exact ⟨rfl, fun _ _ _ => rfl⟩
  · next diff =>
    have ne : dst ≠ src := fun e => diff (.inr e.symm)
    simp only [ne, ↓reduceIte]
    exact ⟨by omega, fun _ a b => by simp [a,b]⟩

theorem frame_gas {parent child : Frame} {k target args gas}
    (h : parent.child k target args gas = some child) : child.gas = gas := by
  cases k <;> simp only [Frame.child] at h
  · split at h <;> cases h; rfl
  all_goals cases h; rfl

/-- Structured inversion of the instruction evaluator, including the
    mandatory stack decode against the currently installed parent code. -/
structure Entered (p : Running S O) (t : Ticket S O) : Prop where
  opcode : parse ((p.journal.ledger.code p.env.codeAt)[p.cpu.pc]?.getD 0)
    p.cpu.stack = .call t.msg
  affordable : overhead p t.msg ≤ p.env.gas
  funds : t.msg.transfer ≤ p.journal.ledger.balance p.env.owner
  depth : p.journal.depth + 1 ≤ 1024
  touch : t.suspended.journal = p.journal.touch t.msg.target
  owner : t.suspended.env.owner = p.env.owner
  history : t.suspended.observations = p.observations
  reserved : t.suspended.env.gas = p.env.gas - overhead p t.msg -
    forwarded (p.env.gas - overhead p t.msg) t.msg.requested
  dispatch : p.env.child t.msg.kind t.msg.target
    (EVM.slice (EVM.slice p.cpu.memory 0 (t.msg.memorySize p.cpu.memory))
      t.msg.inOffset t.msg.inSize)
    (forwarded (p.env.gas - overhead p t.msg) t.msg.requested + stipend t.msg) = some t.child

theorem entered (h : beginCall p = .entered t) : Entered p t := by
  unfold beginCall at h
  dsimp only at h
  split at h <;> try contradiction
  next msg parsed =>
    simp only [invoke] at h
    split at h
    · contradiction
    next paid =>
      split at h
      · contradiction
      next child routed =>
        split at h
        · contradiction
        next allowed =>
          cases h
          exact ⟨parsed, Nat.le_of_not_gt paid, by dsimp; omega, by omega, rfl, rfl, rfl, rfl, routed⟩

theorem gas (h : beginCall p = .entered t) :
    p.env.gas + stipend t.msg =
      overhead p t.msg + t.suspended.env.gas + t.child.gas ∧
    t.suspended.env.gas ≥ (p.env.gas - overhead p t.msg) / 64 ∧
    t.child.gas ≤ t.msg.requested + stipend t.msg := by
  have facts := entered h
  have afford := facts.affordable
  rw [frame_gas facts.dispatch, facts.reserved]
  unfold forwarded
  omega

/-- Fuel decreases even if the child uses none of the value stipend. -/
theorem decrease (h : beginCall p = .entered t) {a : Attempt (Journal S) O}
    (metered : a.gasLeft ≤ t.child.gas) : (finishCall t a).env.gas < p.env.gas := by
  have cost := (gas h).1
  have fee : stipend t.msg < overhead p t.msg := by
    unfold stipend overhead
    dsimp only
    split <;> split <;> omega
  change t.suspended.env.gas + a.gasLeft < p.env.gas
  omega

theorem rollback (h : beginCall p = .entered t) {a : Attempt (Journal S) O}
    (failed : a.exit.success = false) :
    (finishCall t a).journal = p.journal.touch t.msg.target ∧
    (finishCall t a).returnData = data a.exit ∧
    (finishCall t a).observations = t.suspended.observations ++ a.observed := by
  refine ⟨?_, rfl, rfl⟩
  simp only [finishCall, a.rollback _ failed, (entered h).touch]

theorem delegation (h : beginCall p = .entered t) (delegate : t.msg.kind = .delegateCall) :
    t.child.owner = p.env.owner ∧ t.child.codeAt = t.msg.target ∧
    t.child.sender = p.env.sender ∧ t.child.value = p.env.value ∧
    t.entry.ledger = p.journal.ledger ∧ t.child.readOnly = p.env.readOnly := by
  have route := (entered h).dispatch
  rw [delegate, Frame.child] at route
  have same := Option.some.inj route
  rw [← same]
  simp [Ticket.entry, Message.transfer, delegate, Ledger.transfer, (entered h).touch, Journal.touch]

/-- This is the entry-side static guarantee. The supplied child machine
    must separately justify its own static instruction rules. -/
theorem static_entry (h : beginCall p = .entered t) (ro : p.env.readOnly = true) :
    t.child.readOnly = true ∧ t.entry.ledger = p.journal.ledger := by
  have facts := entered h
  have route := facts.dispatch
  refine ⟨Frame.static_transitive route ro, ?_⟩
  have zero : t.msg.transfer = 0 := by
    unfold Message.transfer
    cases kind : t.msg.kind with
    | call n =>
      simp [kind, Frame.child, ro] at route
      exact route.1
    | _ => rfl
  simp [Ticket.entry, zero, Ledger.transfer, facts.touch, Journal.touch]

/-- Caller rule for any of the three dependency modes. The proof covers
    every child execution on the post-transfer world, including failures. -/
theorem continuation (h : beginCall p = .entered t)
    {body : Bytes → Rule (Journal S) O} {domain : Domain (Journal S)}
    {r : Registry (Journal S) O} {dep : DSL.Dependency}
    (checked : Evidence (Machine.mk (fun j => j.ledger.code) body) domain r dep)
    (env : Assumptions (Machine.mk (fun j => j.ledger.code) body) domain r dep)
    (active : domain t.entry t.child) :
    (∃ out, Step body p out) ∧ ∀ out, Step body p out →
      ∃ a, summary r dep t.entry t.child a ∧ out = .next (finishCall t a) := by
  obtain ⟨total, cover⟩ := discharge _ _ _ _ checked env
  obtain ⟨a, run⟩ := total _ _ active
  simp only [Step, h]
  refine ⟨⟨_, a, run, rfl⟩, ?_⟩
  rintro out ⟨b, next, eq⟩
  exact ⟨b, cover _ _ _ active next, eq⟩

/-- Plug a universal bytecode certificate into a real entered call. -/
theorem run_certified (h : beginCall p = .entered t)
    {image : Bytes} {quote : EVM.Input → EVM.Bill}
    (native : precompile t.child.codeAt = false)
    (installed : t.entry.ledger.code t.child.codeAt = image)
    (body : ∀ i gas, EVM.run image i gas = (quote i).settle gas) :
    execute pureBody p = some (.next (finishCall t
      (Pure.expected (quote (Pure.input t.child)) t.entry t.child.gas))) := by
  simp [execute, h, pureBody, native, installed, body, Pure.observe_settle]

end FormalEVM.World.Calls

import Hence.Core.Sound.Package
import Hence.Core.Sound.Stages

/-! Histories of a contract that can be in several stages.

This is `Package.Explains` for such a contract: anybody sends transactions to
anybody, and each of them moves the contract from one stage to the next. -/
namespace Hence.Core
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Execution Storage Sound

/-- The stages of a contract and what may happen in them. -/
structure Course (Stage : Type) where
  At : State → Stage → Prop
  /-- How the stage changes within one transaction in a block of this time. -/
  Later : Nat → Stage → Stage → Prop
  /-- What one call into the contract does. -/
  Does : State → Frame → Outcome → Stage → Stage → Prop
  /-- The only reason for a call that never ends. -/
  Waits : State → Frame → Stage → Prop

/-- What one transaction did to the contract. -/
structure Course.Answers {Stage : Type} (K : Course Stage) (me : Address) [Hash] (j : State) (f : Frame) (a : Outcome) (s t : Stage) : Prop where
  /-- A transaction sent to the contract itself. -/
  direct : Own me f → K.Does j f a s t
  /-- Every call that the transaction makes, and every call below it, does what its stage says. This includes
      calls that a reverting caller undoes. -/
  nested : ∀ v ∈ talks (f.gas+1) (start j f), ∀ t b, v.result = .called t b →
    Conducts me K.At K.Later K.Does t.entry t.child b ∧
      Watched (Conducts me K.At K.Later K.Does) t.entry (start t.entry t.child) b
  /-- If the transaction is sent to another contract, its calls find the contract in a stage that follows `s`. -/
  reached : f.owner ≠ me → ∀ v ∈ talks (f.gas+1) (start j f), ∀ t b, v.result = .called t b →
    ∃ u, K.At t.entry u ∧ K.Later (blockTime j) s u
  moves : K.Later (blockTime j) s t
  ready : K.At a.pending t

/-- A history. -/
def Course.Explains {Stage : Type} (K : Course Stage) (me : Address) [Hash] : List Transaction → Stage → Prop
  | [], _ => True
  | i :: rest, s => (Own me i.frame → LocalCreate.run i.world i.frame = none → K.Waits i.world i.frame s) ∧
    ∀ a, LocalCreate.run i.world i.frame = some a → ∃ t, K.Answers me i.world i.frame a s t ∧ Explains K me rest t

/-- What the certificate has to supply. -/
structure Course.Holds {Stage : Type} (K : Course Stage) (me : Address) [Hash] (asked : List Bytes) : Prop where
  staged : Staged me asked K.At K.Later K.Does
  /-- An own call that the machine without CREATE does not finish. -/
  open_ : ∀ {j f s}, Own me f → Sane j f → (∀ x ∈ hashed j (start j f), x ∈ asked) → K.At j s → run j f = none →
    K.Waits j f s ∧ ∀ a, LocalCreate.run j f = some a → ∃ t, K.At a.pending t ∧ K.Later (blockTime j) s t ∧ K.Does j f a s t

namespace Sound
variable [H : Hash] {me : Address} {asked : List Bytes} {j entry : State} {p : Process} {f : Frame} {a : Outcome}

/-- The code of a contract stays where it is during a whole transaction. -/
theorem drive_code {n : Nat} (done : LocalCreate.drive entry n p = some a) (x : Address)
    (first : entry.ledger.code x ≠ []) (now : p.journal.ledger.code x = entry.ledger.code x) :
    a.pending.ledger.code x = entry.ledger.code x := by
  induction n generalizing p with
  | zero => contradiction
  | succ n ih =>
    rw [LocalCreate.drive] at done
    cases act : LocalCreate.step p <;> rw [act] at done <;> dsimp only at done
    case unsupported => contradiction
    case halt e left =>
      cases done
      unfold close
      dsimp only
      split
      · exact now
      · rfl
    case next q => exact ih done ((top_code act x (now ▸ first)).trans now)
    case enter t =>
      cases ran : run t.entry t.child <;> rw [ran] at done
      · contradiction
      next b => exact ih done ((congrFun (resume_code (top_enter act) ran) x).trans now)

theorem top_kept (done : LocalCreate.run j f = some a) (x : Address) (some_ : j.ledger.code x ≠ []) :
    a.pending.ledger.code x = j.ledger.code x := by
  unfold LocalCreate.run at done
  split at done
  · contradiction
  · exact drive_code done x some_ rfl

end Sound

variable [H : Hash] {Stage : Type} {K : Course Stage} {me : Address} {asked : List Bytes} {j : State} {f : Frame} {a : Outcome}

/-- One transaction to any contract. -/
theorem Course.Holds.answer (cert : K.Holds me asked) {s : Stage} (sane : Sane j f) (routed : Routed me f)
    (at_ : K.At j s) (known : ∀ b ∈ (factoryGame j f).asked H, b ∈ asked) (ran : LocalCreate.run j f = some a) :
    ∃ t, K.Answers me j f a s t := by
  have D := cert.staged
  have runs : World.Calls.precompile f.codeAt = false ∧ LocalCreate.drive j (f.gas+1) (start j f) = some a := by
    unfold LocalCreate.run at ran
    split at ran
    · contradiction
    · exact ⟨Bool.eq_false_iff.mpr (by assumption),ran⟩
  have asks : ∀ b ∈ (followCreate j (f.gas+1) (start j f)).asked H, b ∈ asked := fun b m =>
    known b (by rw [factoryGame,ite_eq_right (by simp [runs.1])]; exact m)
  have facts := talks_known sane.start asks
  have nested : ∀ v ∈ talks (f.gas+1) (start j f), ∀ t b, v.result = .called t b →
      Conducts me K.At K.Later K.Does t.entry t.child b ∧
        Watched (Conducts me K.At K.Later K.Does) t.entry (start t.entry t.child) b := fun v m t b e =>
    have ⟨sane,ran,known⟩ := facts v m t b e
    have kept := D.call sane known ran
    ⟨kept.meets,kept.nested⟩
  by_cases own : f.owner = me
  · have mine : Own me f := ⟨own,routed own⟩
    have hashes : ∀ x ∈ hashed j (start j f), x ∈ asked := fun b m => known b (hashed_within b m runs.1)
    have ⟨t,ready,moves,does⟩ : ∃ t, K.At a.pending t ∧ K.Later (blockTime j) s t ∧ K.Does j f a s t := by
      cases low : run j f with
      | some b =>
        have := (run_agrees low).1
        rw [ran] at this
        cases this
        exact D.frame mine sane hashes low at_
      | none => exact (cert.open_ mine sane hashes at_ low).2 a ran
    exact ⟨t,fun _ => does,nested,fun h => absurd own h,moves,ready⟩
  · have ⟨head,rest⟩ := D.top sane.start own at_ rfl ⟨s,at_,D.refl _ _⟩ asks
    obtain ⟨t,ready,moves⟩ := rest a runs.2
    exact ⟨t,fun h => absurd h.1 own,nested,fun _ v m t b e => (head v m t b e).2.2,moves,ready⟩

/-- What ties the transactions of a history together, for example that code is not removed. -/
def Linked [Hash] (Link : State → State → Prop) : List Transaction → State → Prop
  | [], _ => True
  | i :: rest, j => Link j i.world ∧ ∀ a, LocalCreate.run i.world i.frame = some a → Linked Link rest a.pending

/-- Any history. `next` says that a stage does not end between two transactions. -/
theorem Course.Holds.explains (cert : K.Holds me asked) {Link : State → State → Prop} {Time : Nat → Prop}
    (next : ∀ {i : Transaction} {j s}, K.At j s → i.Follows me j → Link j i.world → Time i.time → K.At i.world s)
    (txs : List Transaction) {j : State} {s : Stage} (at_ : K.At j s) (lawful : Lawful me txs j)
    (linked : Linked Link txs j) (timed : ∀ i ∈ txs, Time i.time)
    (known : ∀ b ∈ hashedRuns Transaction.turn txs j, b ∈ asked) (native : World.Calls.precompile me = false) :
    K.Explains me txs s := by
  induction txs generalizing j s with
  | nil => trivial
  | cons i rest ih =>
    obtain ⟨link,later⟩ := lawful
    obtain ⟨tie,ties⟩ := linked
    have here := next at_ link tie (timed i List.mem_cons_self)
    rw [hashedRuns] at known
    have mine : ∀ b ∈ (factoryGame i.world i.frame).asked H, b ∈ asked := fun b m =>
      known b (List.mem_append_left _ m)
    refine ⟨fun own stop => ?_,fun a ran => ?_⟩
    · have hashes : ∀ x ∈ hashed i.world (start i.world i.frame), x ∈ asked := fun b m =>
        mine b (hashed_within b m (by rw [own.2]; exact native))
      have low : run i.world i.frame = none := by
        cases low : run i.world i.frame with
        | none => rfl
        | some b => rw [(run_agrees low).1] at stop; cases stop
      exact (cert.open_ own link.sane hashes here low).1
    · obtain ⟨t,answers⟩ := cert.answer link.sane link.routed here mine ran
      refine ⟨t,answers,ih answers.ready (later a ran) (ties a ran) (fun k m => timed k (List.mem_cons_of_mem _ m))
        fun b m => known b (List.mem_append_right _ ?_)⟩
      rw [Transaction.turn,factoryGame_eval,ran]; exact m

/-! ### From the creation on -/

omit H in
theorem birth_time [H : Hash] {o : Order} {c : Bytes} (native : World.Calls.precompile o.me = false)
    (h : birth o c = some (.created j)) : blockTime j = blockTime o.world := by
  unfold birth at h
  split at h
  · cases h
  cases done : World.Execution.eval (o.entry c) (start (o.entry c) (o.frame c)) with
  | none => rw [done] at h; cases h
  | some out =>
    rw [done] at h
    have ran : run (o.entry c) (o.frame c) = some out := by
      unfold run
      rw [ite_eq_right (by rw [show (o.frame c).codeAt = o.me from rfl,native]; decide)]
      exact done
    have same : blockTime (o.entry c) = blockTime o.world := by
      unfold blockTime Order.entry World.Calls.Ledger.transfer
      dsimp only
      split <;> rfl
    obtain ⟨k,e,left,seen⟩ := out
    cases e with
    | returned code =>
      unfold Birth.settle at h
      dsimp only at h
      split at h
      · cases h; exact (ran_time ran).trans same
      · cases h
    | reverted | exception | refused => cases h

/-- `Package.Conforms` for a contract in stages. A creation in any world begins with the stage `first s`, and any
    lawful history after it is explained. -/
def Package.Unfolds (P : Package) (init : Bytes) {Stage : Type} (K : Hash → List Bytes → Address → Course Stage)
    (first : Spec.State → Stage) (Link : State → State → Prop) (Time : Nat → Prop) [H : Hash] (need : Nat) (o : Order)
    (txs : List Transaction) : Prop :=
  o.Lawful → Spec.accepts P.spec.creation.inputs o.args = true → P.Ticks (blockTime o.world) → Time (blockTime o.world) →
    ∃ asked b, birth o (P.initcode init o) = some b ∧ ¬ Collides H P.layout.fieldBits asked ∧
      P.Begins init asked need o b ∧
      (o.intrinsic (P.initcode init o) + need ≤ o.gas → P.Settles init asked o b) ∧
      ∀ j, b = .created j → Core.Lawful o.me txs j → Linked Link txs j → (∀ i ∈ txs, Time i.time) →
        (∀ p ∈ hashedRuns Transaction.turn txs j, p ∈ asked) ∧
        ∀ s, P.At asked (account o.me j) (.idle s) → (K H asked o.me).Explains o.me txs (first s)

/-- `Package.Guarantee` for a contract in stages. -/
structure Package.Pledge (P : Package) (init : Bytes) (need : Nat) {Stage : Type}
    (K : Hash → List Bytes → Address → Course Stage) (first : Spec.State → Stage) (Link : State → State → Prop)
    (Time : Nat → Prop) : Prop where
  /-- Every bound of the statement fits a block. -/
  affordable : P.Affordable init need
  /-- No two methods share a selector. -/
  wire : Abi.static P.spec = true
  /-- For every hash function, a creation and a history in which no two hashed inputs collide. -/
  exact : ∀ [H : Hash] (asked : List Bytes) (o : Order) (txs : List Transaction),
    (∀ b ∈ (birthGame o (P.initcode init o)).asked H, b ∈ asked) →
    (∀ j, birth o (P.initcode init o) = some (.created j) → ∀ b ∈ hashedRuns Transaction.turn txs j, b ∈ asked) →
    ¬ Collides H P.layout.fieldBits asked → P.Unfolds init K first Link Time need o txs
  /-- For a random hash, an adversary that computes at most `offline` hashes and pays for at most `gas` gas almost
      never sees anything else. -/
  likely : ∀ (A : Adversary) (offline gas : Nat),
    (∀ H, A.offline P init H ≤ offline) → (∀ H, A.gas P init H ≤ gas) →
    ∀ {domain : List Bytes}, domain.Nodup → (∀ H, ∀ p ∈ (A.game P init).asked H, p ∈ domain) →
    ∀ H, Pr domain H (fun G =>
        ¬ P.Unfolds init K first Link Time (H := G) need (A.order.eval G) ((A.game P init).eval G).1) ≤
      (((offline + gas/30) * (offline + gas/30 - 1) * 2^P.layout.fieldBits : Nat) : Rat) / (2^256 : Nat)

omit H in
/-- What the stages, the creation and the prices have to say together. -/
theorem Package.pledge {P : Package} {init : Bytes} {need : Nat} {K : Hash → List Bytes → Address → Course Stage}
    {first : Spec.State → Stage} {Link : State → State → Prop} {Time : Nat → Prop}
    (creation : P.Constructor init need) (affordable : P.Affordable init need) (wire : Abi.static P.spec = true)
    (holds : ∀ (H : Hash) (asked : List Bytes) (me : Address), ¬ Collides H P.layout.fieldBits asked →
      World.Calls.precompile me = false → (K H asked me).Holds me asked)
    (start_ : ∀ (H : Hash) {asked : List Bytes} {me : Address} {j : State} {s : Spec.State}, Time (blockTime j) →
      P.At asked (account me j) (.idle s) → (K H asked me).At j (first s))
    (next : ∀ (H : Hash) {asked : List Bytes} {me : Address} {i : Transaction} {j : State} {s : Stage}, (K H asked me).At j s →
      i.Follows me j → Link j i.world → Time i.time → (K H asked me).At i.world s) :
    P.Pledge init need K first Link Time := by
  have lives : ∀ (H : Hash) (asked : List Bytes) (o : Order) (txs : List Transaction),
      (∀ b ∈ (birthGame o (P.initcode init o)).asked H, b ∈ asked) →
      (∀ j, birth (H := H) o (P.initcode init o) = some (.created j) →
        ∀ b ∈ hashedRuns (H := H) Transaction.turn txs j, b ∈ asked) →
      ¬ Collides H P.layout.fieldBits asked → P.Unfolds init K first Link Time (H := H) need o txs := by
    intro H asked o txs made called safe ok args tick time
    obtain ⟨b,done,begins⟩ := creation.creates ok args tick made safe
    refine ⟨asked,b,done,safe,begins,begins.decided,fun j e lawful linked timed => ?_⟩
    subst e
    refine ⟨called j done,fun s ready => ?_⟩
    have same : blockTime j = blockTime o.world := birth_time ok.native done
    exact (holds H asked o.me safe ok.native).explains (next H) txs (start_ H (by rw [same]; exact time) ready) lawful linked
      timed (called j done) ok.native
  exact ⟨affordable,wire,fun asked o txs made called safe => lives _ asked o txs made called safe,
    fun A offline gas less cheap _ nodup cover H =>
      A.sound P init P.layout.fieldBits (fun G o txs => P.Unfolds init K first Link Time (H := G) need o txs)
        lives offline gas less cheap nodup cover H⟩

end Hence.Core

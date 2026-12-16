import FormalEVM.IR.Auto.Batch.PairDispatch

/-! One closure rule for mixed deployments. An ordinary method may issue
foreign calls, but cannot silently change the binary table. A local table
mutation must identify both the single modified cell and its journal. -/
namespace FormalEVM.IR.Auto.Batch.PairHistory
open EVM World.Execution DSL.Fixed FrameProof Coverage PairReceipts
set_option maxHeartbeats 1000000

variable {guarded : Bool} {σ : Type} {boot code : Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
  {slots : σ → List Nat} {pairs : σ → Nat → Nat → Nat} {safe : σ → Prop}
  {p : Bucket.Plan} {events : List Event} {ds : List (Endpoint σ)}
  {gs : List (Group σ)} {r w : List Nat} {live : LP.Scope}
  {j : State} {f : World.Frame} {a b : σ} {o : Outcome}

def Update (events : List Event) (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat)
    (j : State) (a : σ) (f : World.Frame) (o : Outcome) (d : Endpoint σ)
    (res : DSL.Fixed.Result σ) :=
  (pairs res.state = pairs a ∧ Applied slots (project j f.owner) res.state (project o.pending f.owner)) ∨
  (res.logs.all (Eventful.legal events) = true ∧
    (project o.pending f.owner).logs =
      (project j f.owner).logs ++ res.logs.map (Eventful.encodeLog f.owner.val) ∧
    PairWrites.effect slots pairs (key d f) a res.state (project j f.owner) (project o.pending f.owner))

inductive Transition (events : List Event) (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat)
    (ds : List (Endpoint σ)) (j : State) (a : σ) (f : World.Frame) (o : Outcome) : σ → Prop where
  | abort (failed : o.exit.success = false) (rollback : o.pending = j) :
      Transition events slots pairs ds j a f o a
  | commit {d : Endpoint σ} (mem : d ∈ ds) (hit : Hit f d) (allow : Allows f d)
      (free : ¬Gate.locked j f.owner) (tr : Transcript) (res : DSL.Fixed.Result σ)
      (path : (Remote.program d a j f).replay tr = some (.success res))
      (output : o.exit = .returned (payload res.values))
      (change : Update events slots pairs j a f o d res)
      (release : o.pending.ledger.state.transient f.owner 0 = 0) :
      Transition events slots pairs ds j a f o res.state

theorem Transition.advance {start : σ} (step : Transition events slots pairs ds j a f o b)
    (past : DSL.Fixed.History ds start a) : DSL.Fixed.History ds start b := by
  cases step with
  | abort => exact past
  | @commit d mem _ _ _ tr res path _ _ _ =>
    refine History.step (c := Surface.message j f)
      (xs := Surface.params d.header (World.Pure.input f))
      (locked := false) (static := false) (tr := tr) (ans := .success res) past mem ?_
    unfold Remote.program at path
    cases h : d.header.accepts (Surface.params d.header (World.Pure.input f)) <;>
      simpa only [Endpoint.run,Endpoint.admit,h,Bool.not_true,Bool.not_false,
        Bool.false_or,Bool.false_and,Bool.false_eq_true,↓reduceIte] using path

private theorem validAfter {s t : Storage.State} {k : Nat × Nat}
    (change : PairWrites.effect slots pairs k a b s t)
    (valid : s.Valid) (slotWords : Words slots b) (word : ∀ x y, pairs b x y < modulus) : t.Valid := by
  let base := assign s.current (LP.limit k.1 k.2) (pairs b k.1 k.2)
  have applied : Applied slots {current := base} b t := change.2
  apply applied.valid _ slotWords
  intro x hx
  change base x < modulus
  unfold base assign
  split
  · exact word _ _
  exact valid x hx

theorem close (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w guarded)
    (sep : LP.Separate live) (pre : Ready live slots pairs safe a (project j f.owner))
    (step : Effects events slots pairs ds live j a f o) :
    ∃ b, Transition events slots pairs ds j a f o b ∧ Ready live slots pairs safe b (project o.pending f.owner) := by
  have abort (fail : o.exit.success = false) (back : o.pending = j) :
      ∃ b, Transition events slots pairs ds j a f o b ∧ Ready live slots pairs safe b (project o.pending f.owner) :=
    ⟨a,.abort fail back,back.symm ▸ pre⟩
  rcases step with ⟨fail,back⟩ | ⟨d,mem,hit,allow,free,proof⟩
  · exact abort fail back
  have stable {tr : Transcript} {res : DSL.Fixed.Result σ}
      (path : (Remote.program d a j f).replay tr = some (.success res)) :
      safe res.state ∧ Words slots res.state ∧ ∀ x y, pairs res.state x y < modulus := by
    let ctx := Surface.message j f
    let xs := Surface.params d.header (World.Pure.input f)
    have words := pre.1.1.words pre.2.1 (Nat.le_trans (cert.disjoint a) (by decide))
    exact ⟨(cert.preserved d mem a ctx xs pre.2.2.1 (canonical j f)).success path,
      (cert.bounded d mem a ctx xs words (canonical j f)).success path,
      (cert.boundedPairs d mem a ctx xs pre.2.2.2 (canonical j f)).success path⟩
  rcases proof with ⟨preserves,normal⟩ | ⟨active,write⟩
  · cases normal with
    | abort fail back => exact abort fail back
    | commit tr res path out applied release =>
      have same : pairs res.state = pairs a :=
        (preserves a _ _ rfl (canonical j f)).success path
      obtain ⟨ok,words,bounds⟩ := stable path
      exact ⟨res.state,.commit mem hit allow free tr res path out (.inl ⟨same,applied⟩) release,
        pre.1.regular same applied (cert.disjoint _),applied.valid pre.2.1 words,ok,bounds⟩
  cases write with
  | abort fail back => exact abort fail back
  | commit valid res result out legal logs change release =>
    have path : (Remote.program d a j f).replay [] = some (.success res) := by rw [result]; rfl
    obtain ⟨ok,words,bounds⟩ := stable path
    exact ⟨res.state,.commit mem hit allow free [] res path out (.inr ⟨legal,logs,change⟩) release,
      pre.1.write sep (active valid) change (cert.disjoint _),
      validAfter change pre.2.1 words bounds,ok,bounds⟩

structure ReceiptAt (guarded : Bool) (p : Bucket.Plan) (events : List Event) (slots : σ → List Nat)
    (pairs : σ → Nat → Nat → Nat) (ds : List (Endpoint σ)) (gs : List (Group σ))
    (j : State) (a : σ) (f : World.Frame) (o : Outcome) (b : σ) : Prop where
  actual : World.Execution.run j f = some o
  classified : Classification p ds gs slots j a f guarded
  transition : Transition events slots pairs ds j a f o b

abbrev Receipt {σ : Type} := @ReceiptAt σ true

theorem ReceiptAt.rejection {raw : Bytes} (step : ReceiptAt guarded p events slots pairs ds gs j a f o b)
    (rev : o.exit = .reverted raw) : Rejection ds j a f raw :=
  step.classified.rejection step.actual rev

theorem ReceiptAt.exception (step : ReceiptAt guarded p events slots pairs ds gs j a f o b)
    (ex : o.exit = .exception) : o.gasLeft = 0 ∧ ExactCause ds gs j f :=
  step.classified.exactException step.actual ex

end FormalEVM.IR.Auto.Batch.PairHistory

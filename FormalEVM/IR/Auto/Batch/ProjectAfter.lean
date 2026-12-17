import FormalEVM.IR.Auto.Batch.ProjectDirect

/-! Reuse the verified client activation for arbitrary continuations. Tokens
    may already carry balances and approvals from earlier transactions. -/
namespace FormalEVM.IR.Auto.Batch.ProjectReplay.ProjectSymbolic
open World World.Execution Proof ServiceReplay DSL.Fixed FrameProof ProjectNetwork
attribute [local irreducible] World.Execution.run World.Execution.step Creation.run driveJournal

variable {σ : Type} {ctor : Constructor σ} {targets : σ → List Nat}
    {txs : List Transaction} {images : Images} {declared : List (Nat × Address)}

/-- The source and bytecode checks stop on the same first client CREATE.
    Recover the selected addresses without evaluating the trace again. -/
theorem selectedAt {d : Start} {z : σ}
    (bound : ProjectReplay.binds ctor targets declared txs = true)
    (found : locate images txs = some d)
    (source : ctor.init ⟨d.tx.sender.val,d.tx.target.val,d.tx.now.val⟩
      (decode (ctor.inputs.flatMap Field.layout).length d.tx.input) = .done z) :
    targets z = declared.map (fun role => role.2.val) := by
  unfold locate at found
  generalize ({ledger := {state := {}}} : State) = j at found
  dsimp only [ProjectReplay.binds] at bound
  generalize ([] : List (Nat × Address)) = prev at bound
  induction txs generalizing j prev with
  | nil => contradiction
  | cons t ts ih =>
    rw [locateFrom] at found
    cases h : checkTx images j t <;> rw [h] at found <;> try contradiction
    rw [List.forIn_cons] at bound
    cases kind : t.deploy with
    | none =>
      simp [kind] at found; simp only [kind] at bound
      exact ih _ found _ bound
    | some i =>
      cases i with
      | succ i =>
        simp [kind] at found; simp only [kind] at bound
        exact ih _ found _ bound
      | zero =>
        simp only [kind,beq_self_eq_true,↓reduceIte,Option.some.injEq] at found
        subst d
        simp only [kind,beq_self_eq_true,↓reduceIte,source] at bound
        change (targets z == _ && declared.all prev.contains) = true at bound
        simp only [Bool.and_eq_true,beq_iff_eq] at bound
        exact bound.1

variable {boot rt : Bytes} {others : Images} {ds : List (Endpoint σ)} {r w : List Nat}
    {p0 : Timed.Plan} {slots : σ → List Nat} {pairs : σ → Nat → Nat → Nat}
    {safe : σ → Prop} {p : Bucket.Plan} {events : List Event}
    {gs : List (IR.Auto.Coverage.Group σ)} {i : Nat} {x : Address} {guarded : Bool}
    {interfaces : List (List DSL.Fixed.Header)} {codes : List Bytes} {domains : Domains} {a b : Audit}

/-- The address-specific collision check spans both sides of activation. -/
def startedDomain (txs : List Transaction) (x : Address) (ds : List (Endpoint σ))
    (r w : List Nat) : Domains :=
  fun _ qs => [(x,PairNetwork.keys ds r w
    (Bootstrap.before x txs ++ ServiceRoots.Checks.footprint x qs))]

theorem startedKeys : ResolvesAll (startedDomain txs x ds r w)
    (provider images txs i x boot rt p0 ctor slots pairs safe p events ds gs r w guarded)
    (providerResult images txs i x boot rt p0 ctor slots pairs safe p events ds gs r w guarded) := by
  intro j item net xs qs k h proof
  refine resolveProvider ?_ proof
  simp only [passes,startedDomain,List.all_cons,List.all_nil,Bool.and_true] at h
  exact h

/-- The suffix of txs is replaced by an arbitrary list of requests. There is
    no assumption that the prefix was a sequence of uninterrupted CREATEs. -/
def AutomaticAfter (boot rt : Bytes) (others : Images) (declared : List (Nat × Address))
    (txs : List Transaction) (ds : List (Endpoint σ)) (r w : List Nat)
    (domains : Domains) (result : Audit) : Prop :=
  let images := (boot,rt)::others
  ∃ d s fee, locate images txs = some d ∧
    Creation.run (boot ++ d.tx.input) d.request = .created rt s fee ∧
    let start := Creation.activate d.request.addr rt s d.peers {}
    let root := client d boot rt s fee
    let net := plan images declared start root
    ∀ xs, directCalls d.request.addr declared xs = true →
      if eligible ds r w d.request.addr declared xs then
        ∃ qs k, driveJournal start xs = some (qs,k) ∧ ServiceNetwork.Observed net qs k ∧
          if passes domains root qs then result start root net xs qs k else Conflict domains root qs
      else Collision (rootKeys ds r w d.request.addr xs)

theorem automaticAfter
    (cert : PairCertificate boot rt p0 ctor slots pairs safe p events ds gs r w)
    (fixed : FixedPeers targets ds) (routes : Routes interfaces targets ds)
    (providers : Remote.Supplies interfaces codes)
    (leaves : codes.all World.Execution.Coverage.localOnly = true)
    (matching : providerCodes ((boot,rt)::others) declared = codes)
    (bound : ProjectReplay.binds ctor targets declared txs = true)
    (resolved : ResolvesAll domains a b)
    (prior : Certified boot rt others declared txs a) :
    AutomaticAfter boot rt others declared txs ds r w domains b := by
  obtain ⟨d,s,fee,found,made,ready,run⟩ := prior
  refine ⟨d,s,fee,found,made,?_⟩
  dsimp only
  intro xs direct
  split
  next ok =>
    have admit := activated cert fixed routes providers leaves matching made ready
      (fun _ source => selectedAt bound found source)
    obtain ⟨qs,k,ran,_,_,seen,_,audit⟩ := run xs (admit xs ok)
    refine ⟨qs,k,ran,seen,?_⟩
    split
    · exact resolved (by assumption) audit
    · exact conflict (Bool.eq_false_iff.mpr (by assumption))
  next bad =>
    simp only [eligible,direct,Bool.true_and] at bad
    exact PairScope.conflict (Bool.eq_false_iff.mpr bad)

/-- Keep the original receipt proof as well as the arbitrary continuation. -/
theorem extend {α β γ : Prop} (delivery : α ∧ β) (next : α → γ) : (α ∧ β) ∧ γ :=
  ⟨delivery,next delivery.1⟩

end FormalEVM.IR.Auto.Batch.ProjectReplay.ProjectSymbolic

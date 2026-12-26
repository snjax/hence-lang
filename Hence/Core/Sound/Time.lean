import Hence.Core.Sound.Creation

/-! Properties that depend on the block time.

A certificate never needs block times to grow: the contract follows its
specification at any time. A property of the protocol may need it, such as
"the last change is not in the future". Such a property is proved from the
specification alone, and it holds in every history whose block times never
decrease. -/
namespace Hence.Core
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Execution Storage Sound

/-- Block times never decrease, starting from `now`. Transactions of one block
    have the same time. -/
def Chronological : Nat → List Transaction → Prop
  | _, [] => True
  | now, i :: rest => now ≤ i.time ∧ Chronological i.time rest

/-- `I s now` survives every successful entry and the passing of time. Nothing
    here mentions a machine. -/
structure Package.Lasting (P : Package) (I : Spec.State → Nat → Prop) : Prop where
  enter : ∀ {me now s c i r}, Genuine me now c → I s now → P.Runs me now (P.spec.enter s c i) r →
    I r.state now
  ages : ∀ {s now later}, I s now → now ≤ later → I s later

/-- The same for the constructor. -/
def Package.Starts (P : Package) (I : Spec.State → Nat → Prop) : Prop :=
  ∀ {me now c args r}, Genuine me now c → Spec.accepts P.spec.creation.inputs args = true →
    (P.spec.create c args).Permits [] (.success r) → I r.state now

/-- `Explains`, where `I` holds before and after every transaction. The calls
    of a transaction to another contract find a state with `I` as well. -/
def Package.Endures (P : Package) (I : Spec.State → Nat → Prop) [Hash] (asked : List Bytes)
    (me : Address) : List Transaction → Spec.State → Prop
  | [], _ => True
  | i :: rest, s => I s i.time ∧
    (Own me i.frame → LocalCreate.run i.world i.frame = none →
      P.Waits asked me i.world i.frame (.idle s)) ∧
    ∀ a, LocalCreate.run i.world i.frame = some a →
      ∃ t, P.Answers asked me i.world i.frame a s t ∧ I t i.time ∧
        (i.frame.owner ≠ me → ∀ v ∈ talks (i.frame.gas+1) (start i.world i.frame),
          ∀ e b, v.result = .called e b →
            ∃ u, I u i.time ∧ P.At asked (prior me e.entry e.child) (.idle u)) ∧
        Endures P I asked me rest t

variable {P : Package} {I : Spec.State → Nat → Prop} {me : Address}

theorem Package.Lasting.moves (last : P.Lasting I) {now : Nat} {s t : Spec.State}
    (h : P.Moves me now none s t) (start : I s now) : I t now := by
  generalize shut : (none : Doors) = d at h
  induction h using Package.Moves.rec (motive_2 := fun _ _ _ => True) with
  | refl => exact start
  | step c i real _ flow rest _ ih => subst shut; exact ih (last.enter real start flow) rfl
  | done | shut | window => trivial

theorem Package.Lasting.endures [Hash] {asked : List Bytes} (last : P.Lasting I) (txs : List Transaction)
    {now : Nat} {s : Spec.State} (start : I s now) (ordered : Chronological now txs)
    (h : P.Explains asked me txs s) : P.Endures I asked me txs s := by
  induction txs generalizing now s with
  | nil => trivial
  | cons i rest ih =>
    obtain ⟨waits,runs⟩ := h
    have here := last.ages start ordered.1
    refine ⟨here,waits,fun a ran => ?_⟩
    obtain ⟨t,answers,tail⟩ := runs a ran
    have after := last.moves answers.moves here
    refine ⟨t,answers,after,fun other v m e b c => ?_,ih after ordered.2 tail⟩
    obtain ⟨u,moves,at_⟩ := answers.reached other v m e b c
    exact ⟨u,last.moves moves here,at_⟩

/-- What `Conforms` implies for such a property. Its exceptions are those of
    `Conforms`, so the probability in `Guarantee.likely` bounds them too. -/
theorem Package.Conforms.endures [H : Hash] {init : Bytes} {need : Nat} {o : Order}
    {txs : List Transaction} (h : P.Conforms init need o txs) (begins : P.Starts I) (last : P.Lasting I)
    (ok : o.Lawful)
    (timed : P.Ticks (blockTime o.world) ∧ P.Timed txs)
    (ordered : Chronological (blockTime o.world) txs) {j : State}
    (made : birth o (P.initcode init o) = some (.created j)) (lawful : Lawful P.CountsEther o.me txs j) :
    ∃ asked r, ¬ Collides H P.layout.risk asked ∧
      (Abi.create P.spec (ctx (o.entry (P.initcode init o)) (o.frame (P.initcode init o))) o.data).Permits
        [] (.success r) ∧
      P.At asked (account o.me j) (.idle r.state) ∧ P.Endures I asked o.me txs r.state := by
  obtain ⟨asked,b,done,safe,how,_,history⟩ := h ok timed.1
  rw [made] at done
  cases done
  cases how with
  | done j r flow logs ready _ =>
    have ⟨_,⟨_,_,_,args⟩,runs⟩ := Abi.create_done flow
    refine ⟨asked,r,safe,flow,ready,last.endures txs (begins (me := o.me) ?_ args runs) ordered
      ((history j rfl lawful timed.2).2 _ ready)⟩
    have accounts := o.entry_state (P.initcode init o)
    have all : supply (o.entry (P.initcode init o)).ledger.balance < modulus := by
      refine Nat.lt_of_le_of_lt (Nat.le_of_eq ?_) ok.ether
      exact supply_transfer _ ok.funds
    refine ⟨rfl,o.sender.isLt,?_,Nat.lt_of_le_of_lt (le_supply _ _) all,?_,
      o.world.ledger.state.timestamp.isLt,transfer_held _ ok.funds⟩
    · exact Nat.lt_of_le_of_lt (Nat.le_trans ok.funds (le_supply _ _)) ok.ether
    · change (o.entry _).ledger.state.timestamp.val = _
      rw [accounts]; rfl

end Hence.Core

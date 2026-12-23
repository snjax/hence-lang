import Hence.Core.Sound.Offspring

/-! A contract together with the contracts it creates.

A factory is certified like any other package. This adds that every contract it
creates is an instance of a certified package, from its birth to the end of the
history, against the same adversary. -/
namespace Hence.Core
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Execution Storage Sound

/-- A contract that others create, by the name `create` uses. `need` is the
    gas its constructor never exceeds. -/
structure Child where
  name : String
  package : Package
  init : Bytes
  need : Nat

/-- The most that one run of a block spends on `create`, if a contract `n` costs
    `cost n`. Of two branches only one runs. -/
def Spec.Body.creating (cost : String → Nat) : Spec.Body → Nat
  | .stop | .ret _ => 0
  | .step _ _ (.create n ..) rest => cost n + rest.creating cost
  | .step _ _ _ rest => rest.creating cost
  | .branch _ _ yes no rest => max (yes.creating cost) (no.creating cost) + rest.creating cost
  | .inline _ _ _ _ body rest => body.creating cost + rest.creating cost

/-- CREATE keeps one part in 64 of the gas, so this much has to be left for a
    constructor that needs `n`, see `forwards`. -/
def endowment (n : Nat) : Nat := n + n / 63

theorem forwards {n left : Nat} (h : endowment n ≤ left) : n ≤ left - left / 64 := by
  unfold endowment at h; omega

/-- The gas for the contracts that a block creates. An unknown name costs
    nothing here, because no code is certified that creates it. `Package.Sends`
    asks for its initcode. -/
def Package.births (kids : List Child) (b : Spec.Body) : Nat :=
  b.creating fun n => match kids.find? (·.name = n) with
    | some k => endowment k.need
    | none => 0

/-- The bounds of the creator do not count what a constructor uses. Together
    they still fit one transaction, so everything can be created. -/
structure Package.Endowed (P : Package) (init : Bytes) (need : Nat) (kids : List Child) : Prop where
  creation : P.creationPrice init + need + births kids P.spec.creation.body ≤ P.block
  methods : ∀ m ∈ P.spec.methods,
    Package.callPrice m + (P.gas.lookup m.canonical).getD 0 + births kids m.body ≤ P.block
  receive : ∀ m ∈ P.spec.receive.toList, 21000 + P.bare + births kids m.body ≤ P.block

instance (P : Package) (init : Bytes) (need : Nat) (kids : List Child) :
    Decidable (P.Endowed init need kids) :=
  decidable_of_iff (P.creationPrice init + need + Package.births kids P.spec.creation.body ≤ P.block ∧
    (∀ m ∈ P.spec.methods, Package.callPrice m + (P.gas.lookup m.canonical).getD 0 +
      Package.births kids m.body ≤ P.block) ∧
    ∀ m ∈ P.spec.receive.toList, 21000 + P.bare + Package.births kids m.body ≤ P.block)
    ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩,fun ⟨a,b,c⟩ => ⟨a,b,c⟩⟩

/-- The widest storage records decide how many hashes may collide. -/
def Package.width (P : Package) : List Child → Nat
  | [] => P.layout.fieldBits
  | k :: ks => max k.package.layout.fieldBits (width P ks)

structure Package.System (P : Package) (init : Bytes) (need : Nat) (kids : List Child) : Prop where
  main : P.Certificate init need
  /-- The creator deploys exactly the certified initcodes. -/
  names : P.children = kids.map fun k => (k.name,k.init)
  each : ∀ k ∈ kids, k.package.Certificate k.init k.need ∧ k.package.Isolated k.init
  endowed : P.Endowed init need kids

/-- The contract follows its specification, and so does every contract created
    from one of the initcodes, by it or by anybody else. -/
def Package.Together (P : Package) (init : Bytes) (need : Nat) (kids : List Child) [H : Hash]
    (o : Order) (txs : List Transaction) : Prop :=
  P.Conforms init need o txs ∧
    ∃ asked, ¬ Collides H (P.width kids) asked ∧
      ∀ j, birth o (P.initcode init o) = some (.created j) →
        (∀ b ∈ hashedRuns Transaction.turn txs j, b ∈ asked) ∧
        ∀ k ∈ kids, k.package.Grows k.init k.need asked txs

/-- The meaning of the certificates of a creator and all its children. -/
structure Package.Assurance (P : Package) (init : Bytes) (need : Nat) (kids : List Child) : Prop where
  main : P.Guarantee init need
  /-- Every operation fits a transaction, constructors of children included. -/
  endowed : P.Endowed init need kids
  names : P.children = kids.map fun k => (k.name,k.init)
  /-- The children are contracts of their own as well. Each of them may also be
      deployed by a transaction. -/
  each : ∀ k ∈ kids, k.package.Guarantee k.init k.need
  exact : ∀ [H : Hash] (asked : List Bytes) (o : Order) (txs : List Transaction),
    (∀ b ∈ (birthGame o (P.initcode init o)).asked H, b ∈ asked) →
    (∀ j, birth o (P.initcode init o) = some (.created j) →
      ∀ b ∈ hashedRuns Transaction.turn txs j, b ∈ asked) →
    ¬ Collides H (P.width kids) asked → P.Together init need kids o txs
  likely : ∀ (A : Adversary) (offline gas : Nat),
    (∀ H, A.offline P init H ≤ offline) → (∀ H, A.gas P init H ≤ gas) →
    ∀ {domain : List Bytes}, domain.Nodup → (∀ H, ∀ p ∈ (A.game P init).asked H, p ∈ domain) →
    ∀ H, Pr domain H (fun K =>
        ¬ P.Together (H := K) init need kids (A.order.eval K) ((A.game P init).eval K).1) ≤
      (((offline + gas/30) * (offline + gas/30 - 1) * 2^P.width kids : Nat) : Rat) /
        (2^256 : Nat)

private theorem wider {H : Hash} {m n : Nat} {asked : List Bytes} (le : m ≤ n)
    (h : Collides H m asked) : Collides H n asked := by
  obtain ⟨p,hp,q,hq,ne,same⟩ := h
  refine ⟨p,hp,q,hq,ne,?_⟩
  unfold root at same ⊢
  rw [← Nat.add_sub_cancel' le,Nat.shiftRight_add,Nat.shiftRight_add,same]

theorem Package.le_width (P : Package) (kids : List Child) : P.layout.fieldBits ≤ P.width kids ∧
    ∀ k ∈ kids, k.package.layout.fieldBits ≤ P.width kids := by
  induction kids with
  | nil => exact ⟨Nat.le_refl _,fun _ m => absurd m List.not_mem_nil⟩
  | cons k ks ih =>
    refine ⟨Nat.le_trans ih.1 (Nat.le_max_right _ _),List.forall_mem_cons.mpr
      ⟨Nat.le_max_left _ _,fun c m => Nat.le_trans (ih.2 c m) (Nat.le_max_right _ _)⟩⟩

theorem Package.System.assurance {P : Package} {init : Bytes} {need : Nat} {kids : List Child}
    (system : P.System init need kids) : P.Assurance init need kids := by
  have exact_ (H : Hash) (asked : List Bytes) (o : Order) (txs : List Transaction)
      (made : ∀ b ∈ (birthGame o (P.initcode init o)).asked H, b ∈ asked)
      (called : ∀ j, birth o (P.initcode init o) = some (.created j) →
        ∀ b ∈ hashedRuns Transaction.turn txs j, b ∈ asked)
      (safe : ¬ Collides H (P.width kids) asked) : P.Together init need kids o txs :=
    have wide := P.le_width kids
    ⟨system.main.conforms o txs made called fun h => safe (wider wide.1 h),asked,safe,fun j done =>
      ⟨called j done,fun k m => (system.each k m).1.grows (system.each k m).2
        (fun h => safe (wider (wide.2 k m) h)) txs j (called j done)⟩⟩
  exact ⟨system.main.guarantee,system.endowed,system.names,fun k m => (system.each k m).1.guarantee,
    fun asked o txs => exact_ _ asked o txs,
    fun A offline gas less cheap domain nodup cover H =>
      A.sound P init (P.width kids) (fun K o txs => P.Together (H := K) init need kids o txs)
        (fun K => exact_ K) offline gas less cheap nodup cover H⟩

end Hence.Core

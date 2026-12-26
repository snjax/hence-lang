import Hence.Core.Sound.Spares

/-! What each deed of a history does to storage and to the accounts of others, in plain words: a call of one of our
contracts, a creation by others, and a creation by our own code. All of it follows from what `Explained` says about the
deed. -/
namespace Hence.Core
open EVM (Bytes Hash)
open World.Calls World.Execution Storage Sound

variable {P : Package} [H : Hash] {asked : List Bytes}

/-- Whenever others can see a state, a slot has a value only where an entry with a value lies. -/
theorem Package.At.held {x : Sound.Account} {φ : Phase} {s : Spec.State} (h : P.At asked x φ) (confined : P.Confined)
    (is : φ.state? = some s) {k : Nat} (some_ : x.storage k ≠ 0) : ∃ T ks, P.Lies asked T ks k ∧ s T ks ≠ 0 :=
  (confined.values h is k).resolve_right fun no => some_ (no.elim id (·.2))

/-- The world `j` became `k` when `payer` created the contract `me` in the state `s` and paid `value` to it. -/
structure Package.Founds (P : Package) [Hash] (asked : List Bytes) (payer me : World.Address) (value : Nat) (s : Spec.State)
    (j k : State) : Prop where
  /-- `value` goes from `payer` to `me`. Every other account keeps its ether, its code, its storage and the number of its
      creations, and `payer` keeps everything but `value`. -/
  world : Newborn j k payer me value
  /-- Nothing is in the transient storage of the new contract. -/
  transient : k.ledger.state.transient me = fun _ => 0
  /-- A slot of the new contract has a value only where an entry with a value lies. -/
  storage : ∀ x, k.ledger.state.current me x ≠ 0 → ∃ T ks, P.Lies asked T ks x ∧ s T ks ≠ 0

omit H in
theorem Package.At.founds [Hash] {payer me : World.Address} {value : Nat} {s : Spec.State} {j k : State}
    (h : P.At asked (account me k) (.idle s)) (confined : P.Confined) (world : Newborn j k payer me value) :
    P.Founds asked payer me value s j k := by
  refine ⟨world,funext fun x => ?_,fun x some_ => h.held confined rfl some_⟩
  by_cases lock : P.guard = some x
  · have zero := h.phase.1
    unfold Package.lock at zero
    rw [lock] at zero
    exact zero
  · exact h.quiet x lock

namespace Open

/-- What a deed does to the accounts of all others and to the storage of our contract. -/
def Deed.Spares [Hash] (asked : List Bytes) : Deed → Prop
  | .visit v => v.Spares asked
  -- a failed creation has no world of its own, see `founded`
  | .birth C o b => ∀ j, b = some (.created j) → ∃ r : Spec.Outcome,
      (Abi.create C.package.spec (ctx (o.entry (C.package.initcode C.init o)) (o.frame (C.package.initcode C.init o))) o.data).Permits
        [] (.success r) ∧ C.package.Founds asked o.sender o.me o.value r.state o.world j
  -- the EVM counts what the creator has tried to create, also if it fails, see `Talk.Leaves`
  | .child C data value v =>
      let start := counted v.parent.journal v.parent.env.owner
      ((v.reply (.create "" [] [] 0)).Fails → Unchanged v.parent.journal v.after ∨ Unchanged start v.after) ∧
      (¬ (v.reply (.create "" [] [] 0)).Fails → ∃ r : Spec.Outcome,
        (Abi.create C.package.spec (v.birth value) data).Permits [] (.success r) ∧
        C.package.Founds asked v.parent.env.owner v.fresh value r.state start v.after)

/-- The package of the contract that the deed is about. -/
def Deed.package : Deed → Package
  | .visit v => v.contract.package
  | .birth C .. | .child C .. => C.package

/-- `Guarantee.confined` gives the premise for every contract of the family. -/
theorem Deed.Meets.spares {d : Deed} (h : d.Meets asked) (confined : d.package.Confined) : d.Spares asked := by
  match d, h with
  | .visit v, h => exact Visit.Meets.spares h confined
  | .birth C o b, ⟨_,made,begins,_⟩ =>
    intro j e
    cases made.symm.trans e
    cases begins with
    | done _ r flow _ ready world => exact ⟨r,flow,ready.founds confined world⟩
  | .child C data value v, ⟨raised,leaves⟩ =>
    unfold Deed.Spares
    dsimp only
    revert raised leaves
    generalize v.reply (.create "" [] [] 0) = answer
    intro raised leaves
    have lost {said : List UInt8} (h : v.Leaves value (.failed said)) : Unchanged v.parent.journal v.after ∨
        Unchanged (counted v.parent.journal v.parent.env.owner) v.after :=
      (Classical.em (v.Halted value)).elim (fun y => .inl (h.1 y)) fun n => .inr (h.2 n)
    cases raised with
    | barred | short | failed => exact ⟨fun _ => lost leaves,fun made => absurd trivial made⟩
    | done r flow ready => exact ⟨nofun,fun _ => ⟨r,flow,ready.founds confined leaves.2⟩⟩

end Open
end Hence.Core

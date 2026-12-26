import Hence.Core.Sound.Open
import Hence.Core.Spec.Keyed
import Hence.Core.Spec.History
import Hence.Core.Theory.Alone

/-!
The storage says in which state a contract is.

The machine shows the storage, and the specification speaks about states. To say which calls led from one state to
another one, `Follow.lean` has to know that a storage belongs to one state only. This is so if no entry with a value has
a key that is larger than a word, because nobody would see such an entry in the storage.
-/
namespace Hence.Core
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Execution Storage Sound

/-- Either nobody can call the contract while it waits, or the source shows that all its keys are words. Then the storage
    says which state others have left behind. -/
def Spec.traced (p : Core.Spec) : Bool := p.shut || p.worded

/-- Whether a life can say all that happens to the contract, see `Certificate.tells`. While a call waits, a life lets others in by the
    methods that the source names. A contract with a lock closes everything else. Without one it takes ether at any time, so it must have
    no `receive` then, or let nobody in. -/
def Package.traced (P : Package) : Bool := P.spec.traced && (P.guard.isSome || P.spec.shut || P.spec.receive.isNone)

theorem Package.traced_spec {P : Package} (h : P.traced = true) : P.spec.traced = true := (Bool.and_eq_true_iff.mp h).1

theorem Package.traced_ether {P : Package} (h : P.traced = true) (free : P.guard = none) (open_ : P.spec.shut = false) : P.spec.receive = none := by
  simpa [Package.traced,free,open_] using (Bool.and_eq_true_iff.mp h).2

/-- The states that others see have only words as keys. For a contract that lets nobody in it does not matter. -/
def Phase.Worded (p : Core.Spec) (φ : Phase) : Prop := p.shut = false → ∀ s, φ.state? = some s → Spec.Worded s

theorem suits_key : ∀ {ts : List Spec.Ty} {ks : List Nat}, Spec.suits ts ks → (∀ k ∈ ks, k < 2^256) → Spec.keysFit (ts.map Spec.Ty.key) ks
  | [], [], _, _ => trivial
  | t :: _, k :: ks, h, small => by
    refine ⟨?_,suits_key h.2 fun x m => small x (List.mem_cons_of_mem _ m)⟩
    have fits : t.has k = true := (Spec.suits.fits (ts := [t]) (ks := [k]) ⟨h.1,trivial⟩ (by simpa using small k List.mem_cons_self)).1
    cases t with
    | uint => simpa [Spec.Ty.key,Spec.Ty.has,Spec.Ty.bound] using small k List.mem_cons_self
    | _ => exact fits

section
variable {P : Package} [Hash] {asked : List Bytes}

theorem Package.At.valid {x : Account} {φ : Phase} (h : P.At asked x φ) : ∀ s, φ.state? = some s → Spec.Valid P.spec s := by
  intro s e
  have := h.phase
  rcases φ with t | (_ | w)
  · cases e; exact this.2.2
  · cases e
  · cases e; exact this.2.2.2

omit [Hash] in
theorem Package.waiting_state (w : Spec.Window) : (P.waiting w).state? = some w.state := by unfold Package.waiting; split <;> rfl

/-- One storage, one state. -/
theorem Package.At.same (d : P.Determined) {x : Account} {w : Spec.Window} {s : Spec.State} (a : P.At asked x (P.waiting w))
    (b : P.At asked x (P.waiting {w with state := s})) (ha : Spec.Worded w.state) (hb : Spec.Worded s) : w.state = s := by
  funext T ks
  have meet {T : String} {ks : List Nat} (there : ∃ t ∈ P.spec.tables, t.name = T ∧ Spec.suits t.keys ks) (small : ∀ k ∈ ks, k < 2^256) :
      w.state T ks = s T ks := by
    obtain ⟨t,mem,rfl,fit⟩ := there
    exact d a.waits.1 a.waits_fixed a.waits.2.1 b.waits.1 b.waits_fixed b.waits.2.1 t mem ks (suits_key fit small)
  by_cases x : w.state T ks = 0
  · by_cases y : s T ks = 0
    · rw [x,y]
    · exact meet (b.waits.2.2 T ks y) (hb T ks y)
  · exact meet (a.waits.2.2 T ks x) (ha T ks x)

end

/-! ### States of the specification -/

section
variable {P : Package} {me : Address} {now : Nat}

/-- What is known about a flow in which others can call the contract, or cannot. -/
def Traced (p : Core.Spec) (f : Spec.Flow) : Prop :=
  p.shut = true ∧ f.Shut ∨ p.shut = false ∧ p.worded = true ∧ f.Holds fun s => Spec.Valid p s ∧ Spec.Worded s

theorem Package.turn_holds (small : P.spec.worded = true) (d : Doors) {s : Spec.State} (h : Spec.Valid P.spec s ∧ Spec.Worded s) {c : Spec.Ctx}
    (real : c.Real) (i : Spec.Input) : (P.turn d s c i).Holds fun s => Spec.Valid P.spec s ∧ Spec.Worded s := by
  have enter := Spec.enter_worded small real h.1 h.2 i
  unfold Package.turn
  split
  · exact enter
  · unfold Spec.reenter
    split
    · split
      · exact enter
      · trivial
    · trivial

theorem Package.flow_traced (ok : P.spec.traced = true) {φ : Phase} (valid : ∀ s, φ.state? = some s → Spec.Valid P.spec s)
    (words : φ.Worded P.spec) {c : Spec.Ctx} (real : c.Real) (i : Spec.Input) : Traced P.spec (P.flow c i φ) := by
  cases closed : P.spec.shut with
  | true =>
    have : Spec.OneCallAtATime P.spec := ⟨closed⟩
    refine .inl ⟨closed,?_⟩
    rcases φ with t | (_ | w)
    · exact Spec.enter_shut t i
    · trivial
    · unfold Package.flow Package.turn Spec.reenter
      dsimp only
      split
      · split
        · exact Spec.enter_shut _ _
        · trivial
      · trivial
  | false =>
    have small : P.spec.worded = true := by simpa [Spec.traced,closed] using ok
    refine .inr ⟨closed,small,?_⟩
    rcases φ with t | (_ | w)
    · exact P.turn_holds small none ⟨valid t rfl,words closed t rfl⟩ real i
    · trivial
    · exact P.turn_holds small (some w.methods) ⟨valid _ rfl,words closed _ rfl⟩ real i

/-- So does the state that the constructor leaves behind. -/
theorem _root_.Hence.Core.Spec.Born.worded {p : Core.Spec} {me : Nat} {c : Spec.Ctx} {args : List Nat} {r : Spec.Outcome}
    (h : Spec.Born p me c args r) (ok : p.traced = true) : p.shut = false → Spec.Worded r.state := fun shut => by
  have small : p.worded = true := by simpa [Spec.traced,shut] using ok
  have holds := Spec.create_worded small h.real args
  have goes := h.goes
  revert holds goes
  cases p.create c args with
  | done q => rintro holds rfl; exact holds.2
  | fail | stuck | call => exact fun _ h => h.elim

/-- What others do keeps the keys words. -/
theorem Package.Moves.worded (small : P.spec.worded = true) {d : Doors} {s t : Spec.State} (h : P.Moves me now d s t) :
    Spec.Valid P.spec s ∧ Spec.Worded s → Spec.Valid P.spec t ∧ Spec.Worded t := by
  induction h using Package.Moves.rec
    (motive_2 := fun f r _ => (f.Holds fun s => Spec.Valid P.spec s ∧ Spec.Worded s) → Spec.Valid P.spec r.state ∧ Spec.Worded r.state) with
  | refl => exact fun h => h
  | step c i real _ _ ihf ihr => exact fun h => ihr (ihf (P.turn_holds small _ h real.real i))
  | done r => rename_i h; exact h
  | shut s a _ ih => rename_i h; exact ih (h s a)
  | window _ a _ ihm ihr => rename_i h; exact ihr (h.2 _ a (ihm h.1))

end
end Hence.Core

import Hence.Core.Sound.Succession
import Hence.Core.Sound.Ages

/-! The certificates of contracts with upgrades.

The first one is about a version that can be replaced, for every successor. The
second one is about two versions. Both begin with the creation of the first
version and speak about every history of transactions after it. -/
namespace Hence.Core
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution Storage Sound

/-! ### One version -/

namespace Replaceable
variable (B : Replaceable)

/-- The version as it is created. -/
def whole : Package := {B.old with runtime := B.code}

/-- While the first version runs, a call into it can only wait for the code that the authority has named. -/
def Waits (j : State) (f : Frame) : Stage → Prop
  | .first s => ∃ x : Address, Abi.input B.old.spec f.data = .method B.sig [x.val] ∧ B.gate.Allows s (ctx j f)
  | .left _ _ => True

def course (_ : Hash) (asked : List Bytes) (me : Address) : Course Stage where
  At := B.At asked me
  Later := B.Later me
  Does := B.Does asked
  Waits := B.Waits

/-- Everything that is computed for a version that can be replaced. -/
structure Certificate (init : Bytes) (need : Nat) : Prop where
  checked : B.Checked
  creation : B.whole.Constructor init need
  affordable : B.whole.Affordable init need
  wire : Abi.static B.old.spec = true

/-- What it means. Nothing has to be assumed about the transactions but what holds for every contract. -/
def Guarantee (init : Bytes) (need : Nat) : Prop :=
  B.whole.Pledge init need B.course .first (fun _ _ => True) B.old.Ticks

end Replaceable

/-! ### Two versions -/

namespace Succession
variable (C : Succession)

def Waits (j : State) (f : Frame) : Stage → Prop
  | .first s => ∃ x : Address, Abi.input C.old.spec f.data = .method C.sig [x.val] ∧
      C.upgrade.gate.Allows s (ctx j f) ∧ (j.ledger.code x = C.new.runtime → precompile x = true)
  | .second _ _ => False
  | .astray _ _ => True

def course (_ : Hash) (asked : List Bytes) (me : Address) : Course Stage where
  At := C.At asked me
  Later := C.Later me
  Does := C.Does asked
  Waits := C.Waits

/-- The contracts with the code of the second version are still there in the next transaction. That code cannot
    remove itself, so this holds on every chain with the rules of Cancun. -/
def Keeps (j k : State) : Prop := ∀ x, j.ledger.code x = C.new.runtime → k.ledger.code x = C.new.runtime

/-- A transaction can pay for the upgrade and for every method of the second version. -/
structure Affordable : Prop where
  upgrade : 21000 + 16*36 + C.need ≤ C.old.block
  methods : ∀ m ∈ C.new.spec.methods, Package.callPrice m + max (passNeed (4 + 32 * Abi.words m.inputs)
    ((C.new.gas.lookup m.canonical).getD 0)) (lateNeed (4 + 32 * Abi.words m.inputs) (32 * Abi.words m.outputs)) ≤ C.old.block

instance : Decidable C.Affordable :=
  decidable_of_iff (21000 + 16*36 + C.need ≤ C.old.block ∧ ∀ m ∈ C.new.spec.methods, Package.callPrice m +
    max (passNeed (4 + 32 * Abi.words m.inputs) ((C.new.gas.lookup m.canonical).getD 0))
      (lateNeed (4 + 32 * Abi.words m.inputs) (32 * Abi.words m.outputs)) ≤ C.old.block) ⟨fun ⟨a,b⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨a,b⟩⟩

/-- Everything that is proved about two versions. `init` creates the first one. -/
structure Certificate (init : Bytes) (need : Nat) : Prop where
  checked : C.Checked
  creation : C.base.whole.Constructor init need
  affordable : C.base.whole.Affordable init need
  wire : Abi.static C.old.spec = true
  wire' : Abi.static C.new.spec = true
  prices : C.Affordable

/-- What it means. -/
structure Guarantee (init : Bytes) (need : Nat) : Prop where
  lives : C.base.whole.Pledge init need C.course .first C.Keeps C.Ticks
  /-- The invariants of the second version hold when it begins, every new field has a value, and the views that both
      versions have give the same answers. -/
  sound : C.upgrade.Sound C.new.spec
  was : C.upgrade.old = C.old.spec
  wire : Abi.static C.new.spec = true
  prices : C.Affordable

end Succession

/-! ### Proof -/

namespace Sound
variable [H : Hash] {asked : List Bytes} {me : Address} {j k : State} {f : Frame} {s : Spec.State}

/-- A state does not end between two transactions. -/
theorem at_next {P : Package} {V : Bytes} {i : Transaction} (at_ : P.At asked (account me (install me V j)) (.idle s))
    (link : i.Follows me j) : P.At asked (account me (install me V i.world)) (.idle s) := by
  obtain ⟨code,words,brief,lock,stands,valid⟩ := at_
  refine ⟨?_,?_,?_,?_,?_,valid⟩
  · exact (ite_eq_left rfl).trans ((ite_eq_left rfl : (install me V j).ledger.code me = V).symm.trans code)
  · change ∀ k, _ → i.world.ledger.state.current me k < _
    rw [link.storage]; exact words
  · change ∀ k, _ → i.world.ledger.state.transient me k < _
    rcases link.transient with e | e <;> rw [e]
    · exact brief
    · exact fun _ _ => Nat.two_pow_pos 256
  · unfold Package.lock at lock ⊢
    split
    · rfl
    next k eq =>
      rw [eq] at lock
      change i.world.ledger.state.transient me k = 0
      rcases link.transient with e | e <;> rw [e]
      exact lock
  · change Represents _ _ (i.world.ledger.state.current me) _
    rw [link.storage]; exact stands

theorem at_whole {P : Package} {R : Bytes} (at_ : ({P with runtime := R} : Package).At asked (account me j) (.idle s)) :
    j.ledger.code me = R ∧ P.At asked (account me (install me P.runtime j)) (.idle s) :=
  ⟨at_.code,ite_eq_left rfl,at_.words,at_.brief,at_.phase⟩

end Sound

theorem Replaceable.Certificate.guarantee {B : Replaceable} {init : Bytes} {need : Nat} (cert : B.Certificate init need) :
    B.Guarantee init need := by
  refine Package.pledge cert.creation cert.affordable cert.wire ?_ ?_ ?_
  · intro H asked me safe native
    refine ⟨cert.checked.staged safe,fun {j f s} own sane known at_ none_ => ?_⟩
    cases s with
    | first s =>
      obtain ⟨top,x,named,allowed⟩ := cert.checked.waits own native sane known safe at_ none_
      exact ⟨⟨x,named,allowed⟩,fun a ran => by rw [top] at ran; cases ran⟩
    | left x c =>
      have code : j.ledger.code me = B.code := at_
      exact ⟨trivial,fun a ran => ⟨.left x c,(top_kept ran me (by rw [code]; exact cert.checked.solid)).trans code,
        .left x c,.left x c⟩⟩
  · intro H asked me j s time at_
    have ⟨code,at_⟩ := at_whole at_
    exact ⟨code,time,at_⟩
  · intro H asked me i j s at_ link _ time
    cases s with
    | first s => exact ⟨link.code.trans at_.1,time,at_next at_.2.2 link⟩
    | left => exact link.code.trans at_

theorem Succession.Certificate.guarantee {C : Succession} {init : Bytes} {need : Nat} (cert : C.Certificate init need) :
    C.Guarantee init need := by
  have h := cert.checked
  refine ⟨Package.pledge cert.creation cert.affordable cert.wire ?_ ?_ ?_,h.sound,h.was,cert.wire',cert.prices⟩
  · intro H asked me safe native
    refine ⟨h.staged safe,fun {j f s} own sane known at_ none_ => ?_⟩
    cases s with
    | first s =>
      obtain ⟨top,x,named,allowed,other⟩ := h.waits own native sane known safe at_ none_
      exact ⟨⟨x,named,allowed,other⟩,fun a ran => by rw [top] at ran; cases ran⟩
    | second x s =>
      obtain ⟨_,ran⟩ := h.replies own native sane known safe at_
      rw [none_] at ran; cases ran
    | astray x c =>
      have code : j.ledger.code me = C.code := at_
      exact ⟨trivial,fun a ran => ⟨.astray x c,(top_kept ran me (by rw [code]; exact h.solid)).trans code,
        .astray x c,.astray x c⟩⟩
  · intro H asked me j s time at_
    have ⟨code,at_⟩ := at_whole at_
    exact ⟨code,time,at_⟩
  · intro H asked me i j s at_ link keeps time
    cases s with
    | first s => exact ⟨link.code.trans at_.1,time,at_next at_.2.2 link⟩
    | second x s =>
      obtain ⟨code,_,there,native,seat,at_⟩ := at_
      exact ⟨link.code.trans code,time,keeps x there,native,seat,at_next at_ link⟩
    | astray => exact link.code.trans at_

end Hence.Core

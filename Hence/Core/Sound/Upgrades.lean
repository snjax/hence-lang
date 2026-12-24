import Hence.Core.Sound.Succession
import Hence.Core.Sound.Ages
import Hence.Core.Exec.Bounded

/-! The certificates of contracts with upgrades.

The first one is about a version that can be replaced, for every successor. The
second one is about two versions. Both begin with the creation of the first
version and speak about every history after it, with foreign code at any point,
see `Ages.lean`. -/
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

/-- What it means. -/
structure Guarantee (init : Bytes) (need : Nat) : Prop where
  /-- Nothing has to be assumed about other code but what holds for every contract. -/
  lives : B.whole.Pledge init need B.course .first (fun _ _ _ => True) B.old.Ticks
  /-- No field is missing in the states that `lives` speaks about. -/
  determined : B.old.Determined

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

/-- What has to be true about the account that the seat word names, and so only after an upgrade: it keeps the code of
    the second version. By `Guarantee.stays` this code cannot remove or replace itself. An account can still disappear
    at the end of the transaction that created it, if its creation code has executed SELFDESTRUCT (EIP-6780). See
    `scripts/test_core_upgrade.py` for what happens then. -/
def Keeps (me : Address) (j k : State) : Prop := Lasts C.new.runtime (seated j me) j k

/-- A transaction can pay for the upgrade and for every call of the second version, one without data and one that
    selects no method included. The types of the results bound the length of an answer, see `Package.Passes.enough`. -/
structure Affordable : Prop where
  upgrade : 21000 + 16*36 + C.need ≤ C.old.block
  methods : ∀ m ∈ C.new.spec.methods, m.outputs.all Abi.Slot.taken = true ∧ Package.callPrice m + C.new.passed m ≤ C.old.block
  bare : 21000 + C.new.passedBare ≤ C.old.block
  idle : 21000 + 16*4 + C.new.passedIdle ≤ C.old.block

instance : Decidable C.Affordable :=
  decidable_of_iff (21000 + 16*36 + C.need ≤ C.old.block ∧ (∀ m ∈ C.new.spec.methods, m.outputs.all Abi.Slot.taken = true ∧
    Package.callPrice m + C.new.passed m ≤ C.old.block) ∧ 21000 + C.new.passedBare ≤ C.old.block ∧
    21000 + 16*4 + C.new.passedIdle ≤ C.old.block) ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩,fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩

/-- Everything that is proved about two versions. `init` creates the first one. -/
structure Certificate (init : Bytes) (need : Nat) : Prop where
  checked : C.Checked
  creation : C.base.whole.Constructor init need
  affordable : C.base.whole.Affordable init need
  wire : Abi.static C.old.spec = true
  wire' : Abi.static C.new.spec = true
  prices : C.Affordable
  stays : Coverage.localOnly C.new.runtime = true

/-- What it means. -/
structure Guarantee (init : Bytes) (need : Nat) : Prop where
  lives : C.base.whole.Pledge init need C.course .first C.Keeps C.Ticks
  /-- No field is missing in the states of the first version, and none in those of the second one. -/
  determined : C.old.Determined ∧ C.new.Determined
  /-- The invariants of the second version hold when it begins, every new field has a value, and the views that both
      versions have give the same answers. -/
  sound : C.upgrade.Sound C.new.spec
  was : C.upgrade.old = C.old.spec
  wire : Abi.static C.new.spec = true
  prices : C.Affordable
  /-- The code of the second version has no SELFDESTRUCT, creates nothing and runs no other code. -/
  stays : Coverage.localOnly C.new.runtime = true

end Succession

/-! ### Proof -/

namespace Sound
variable [H : Hash] {asked : List Bytes} {me : Address} {j k : State} {f : Frame} {s : Spec.State}

/-- Others leave the state of the contract alone. -/
theorem at_next {P : Package} {V : Bytes} {Link : State → State → Prop} {Time : Nat → Prop}
    (at_ : P.At asked (account me (install me V j)) (.idle s)) (link : Between me Link Time j k) :
    P.At asked (account me (install me V k)) (.idle s) := by
  obtain ⟨code,words,brief,lock,stands,valid⟩ := at_
  refine ⟨?_,?_,?_,?_,?_,valid⟩
  · exact (ite_eq_left rfl).trans ((ite_eq_left rfl : (install me V j).ledger.code me = V).symm.trans code)
  · change ∀ n, _ → k.ledger.state.current me n < _
    rw [link.storage]; exact words
  · change ∀ n, _ → k.ledger.state.transient me n < _
    rcases link.transient with e | e <;> rw [e]
    · exact brief
    · exact fun _ _ => Nat.two_pow_pos 256
  · unfold Package.lock at lock ⊢
    split
    · rfl
    next n eq =>
      rw [eq] at lock
      change k.ledger.state.transient me n = 0
      rcases link.transient with e | e <;> rw [e]
      exact lock
  · change Represents _ _ (k.ledger.state.current me) _
    rw [link.storage]; exact stands

theorem at_whole {P : Package} {R : Bytes} (at_ : ({P with runtime := R} : Package).At asked (account me j) (.idle s)) :
    j.ledger.code me = R ∧ P.At asked (account me (install me P.runtime j)) (.idle s) :=
  ⟨at_.code,ite_eq_left rfl,at_.words,at_.brief,at_.phase⟩

end Sound

theorem Replaceable.Certificate.guarantee {B : Replaceable} {init : Bytes} {need : Nat} (cert : B.Certificate init need) :
    B.Guarantee init need := by
  refine ⟨Package.pledge cert.creation cert.affordable cert.wire ?_ ?_ ?_,Package.determined cert.checked.runtime.complete⟩
  · intro H asked me safe native
    refine ⟨fun own sane funds known ran at_ => cert.checked.frames safe own sane funds known ran at_,
      fun {j f s} own sane funds known at_ none_ => ?_⟩
    cases s with
    | first s => exact (cert.checked.waits own native sane funds known safe at_ none_).2
    | left x c => trivial
  · intro H asked me j s time at_
    have ⟨code,at_⟩ := at_whole at_
    exact ⟨code,time,at_⟩
  · intro H asked me j k s at_ link
    cases s with
    | first s => exact ⟨link.code.trans at_.1,link.time,at_next at_.2.2 link⟩
    | left => exact link.code.trans at_

theorem Succession.Certificate.guarantee {C : Succession} {init : Bytes} {need : Nat} (cert : C.Certificate init need) :
    C.Guarantee init need := by
  have h := cert.checked
  refine ⟨Package.pledge cert.creation cert.affordable cert.wire ?_ ?_ ?_,
    ⟨Package.determined h.base.runtime.complete,Package.determined h.next.complete⟩,h.sound,h.was,cert.wire',cert.prices,cert.stays⟩
  · intro H asked me safe native
    refine ⟨fun own sane funds known ran at_ => h.frames safe own sane funds known ran at_,fun {j f s} own sane funds known at_ none_ => ?_⟩
    cases s with
    | first s => exact (h.waits own native sane funds known safe at_ none_).2
    | second x s =>
      obtain ⟨_,ran⟩ := h.replies own native sane funds known safe at_
      rw [none_] at ran; cases ran
    | astray x c => trivial
  · intro H asked me j s time at_
    have ⟨code,at_⟩ := at_whole at_
    exact ⟨code,time,at_⟩
  · intro H asked me j k s at_ link
    cases s with
    | first s => exact ⟨link.code.trans at_.1,link.time,at_next at_.2.2 link⟩
    | second x s =>
      obtain ⟨code,_,there,native,seat,at_⟩ := at_
      have word : seatOf j me = Spec.seated (C.upgrade.number+1) x.val := by
        rw [← seat,← seats_word h.seatAfter at_.phase.2.1]; rfl
      have here : seated j me = x := by unfold seated; rw [word]; exact seated_address x
      have keeps := link.link
      unfold Succession.Keeps at keeps
      rw [here] at keeps
      exact ⟨link.code.trans code,link.time,keeps there,native,seat,at_next at_ link⟩
    | astray => exact link.code.trans at_

end Hence.Core

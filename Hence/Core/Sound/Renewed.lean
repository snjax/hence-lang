import Hence.Core.Sound.Upgrades
import Hence.Core.Sound.Founded

/-! One upgrade that succeeds.

If no upgrade could succeed, a theorem about the time after it would be empty.
The example is a history of the kind that `Succession.Guarantee` speaks about.
It is run on the machine of the certificate with the real Keccak function. -/
namespace Hence.Core
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Execution Storage Sound

namespace Succession
variable (C : Succession)

/-- Where the second version stands in the example. -/
def site : Address := ⟨0xc0de00000000000000000002,by decide⟩

/-- The account `who` asks for the upgrade, with exactly the gas that the certificate asks for. Before that somebody has
    deployed the second version. -/
def request (j : State) (who : Address) : Entrance :=
  let data := EVM.write 4 (EVM.methodID C.sig) ++ EVM.write 32 site.val
  ⟨{install site C.new.runtime j with depth := 0},⟨Sample.place,Sample.place,who,0,data,C.need,false⟩⟩

/-- The first version can be created with these arguments, and `who` can then upgrade it. -/
structure Renewed (init : Bytes) (need : Nat) (x : Sample) (who : Address) : Prop where
  founded : C.base.whole.Founded init need x
  upgraded : letI := Hash.keccak
    ∃ j a, birth (x.order C.base.whole init need) (C.base.whole.initcode init (x.order C.base.whole init need)) =
        some (.created j) ∧
      Among Sample.place (C.Keeps Sample.place) C.Ticks j [C.request j who] (some a.pending) ∧
      Abi.input C.old.spec (C.request j who).frame.data = .method C.sig [site.val] ∧
      run (C.request j who).world (C.request j who).frame = some a ∧ a.exit = .returned [] ∧
      seatOf a.pending Sample.place = Spec.seated (C.upgrade.number+1) site.val

def ticks (P : Package) (now : Nat) : Bool := match P.clock with | none => true | some n => decide (now < 2^n)

theorem ticks_sound {P : Package} {now : Nat} (h : ticks P now = true) : P.Ticks now := by
  intro n e
  unfold ticks at h
  rw [e] at h
  exact of_decide_eq_true h

/-- Computed: the upgrade succeeds. -/
def renews (init : Bytes) (need : Nat) (x : Sample) (who : Address) : Bool :=
  let now := blockTime x.world
  x.founds C.base.whole init need && ticks C.old now && ticks C.new now && ticks C.mover now && decide (C.need ≤ allowance 0) &&
  match birth (H := Hash.keccak) (x.order C.base.whole init need) (C.base.whole.initcode init (x.order C.base.whole init need)) with
  | some (.created j) =>
    let i := C.request j who
    decide (Abi.input C.old.spec i.frame.data = .method C.sig [site.val]) &&
    match run (H := Hash.keccak) i.world i.frame with
    | some a => decide (a.exit = .returned []) &&
        decide (seatOf a.pending Sample.place = Spec.seated (C.upgrade.number+1) site.val)
    | none => false
  | _ => false

theorem Renewed.of_check {C : Succession} {init : Bytes} {need : Nat} {x : Sample} {who : Address}
    (ok : C.renews init need x who = true) : C.Renewed init need x who := by
  letI := Hash.keccak
  unfold renews at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨founds,old⟩,new⟩,mover⟩,gas⟩,rest⟩ := ok
  have founded := Package.Founded.of_check founds
  refine ⟨founded,?_⟩
  split at rest
  next j made =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at rest
    obtain ⟨input,rest⟩ := rest
    split at rest
    next a ran =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at rest
      obtain ⟨exit,seat⟩ := rest
      have ⟨time,ether⟩ := birth_after founded.lawful made
      have between : Between Sample.place (C.Keeps Sample.place) C.Ticks j (C.request j who).world :=
        ⟨show (if Sample.place = site then C.new.runtime else j.ledger.code Sample.place) = _ from ite_eq_right (by decide),rfl,.inl rfl,fun here => by
          change (if _ then _ else _) = _
          split
          · rfl
          · exact here,by
          change C.Ticks (blockTime j)
          rw [time]
          exact ⟨ticks_sound old,ticks_sound new,ticks_sound mover⟩⟩
      have sane : Sane (C.request j who).world (C.request j who).frame :=
        ⟨by change supply j.ledger.balance < _; rw [ether]; exact founded.lawful.ether,gas,by change 0 < modulus; decide,by
          change (EVM.write 4 _ ++ EVM.write 32 _).length < _
          rw [List.length_append,EVM.write_length,EVM.write_length]; decide⟩
      refine ⟨j,a,made,.enter between ⟨rfl,rfl⟩ sane (Nat.zero_le _) ran ?_,input,ran,exit,seat⟩
      rw [ite_eq_left (by rw [exit]; rfl)]
      exact .done _
    · cases rest
  · cases rest

end Succession
end Hence.Core

import Hence.Core.Theory.Follow
import Hence.Core.Certify

/-!
From a theorem about a specification to the deployed contract. What is proved for all lives holds for the life that the
contract has had: its creation, its calls, and those that came in while one was waiting, as `Follow.lean` relates them to
the machine.
-/
namespace Hence.Core
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Execution Storage Sound

/-- What `Φ` says about every life holds for every contract that was created from the package. Its creation and its calls that
    lasted are a life with `Φ`: the same callers, payments, block times, arguments, results, events and answers of others. A call
    that came in while the contract was waiting stands with the call that waited (`Call.inside`). Only a static one can be missing,
    since it changes nothing. The storage represents the state of the life after the creation, after each of these calls, also of
    those inside another one, and at the end. This holds in every history without a collision of two hashed inputs. The beginning of a
    history is a history, so it holds between any two transactions.

    Block times never decrease in it (`Open.Forward`). The bytecode cannot enforce that, so it is an assumption about the chain.

    `kept` are the deeds that lasted, see `Open.Forward.Keeps`. Every history has them in which no transaction is sent from the address of
    one of our contracts (`Open.Forward.Apart`). The bytecode cannot check this either. A contract with certified callees has
    to belong to a closed group, as in `Open.Explained`. -/
def Package.Obeys (P : Package) (init : Bytes) (need : Nat) (others : List (String × Child))
    (Φ : Spec.Life P.spec → Prop) : Prop :=
  ∀ [H : Hash] (asked : List Bytes) (j : State) (log : List Open.Deed) (w : Open.Chain),
    let family := P.alone init need ++ others.map Prod.snd
    ∀ past : Open.Forward family asked ⟨j,[]⟩ log w, ¬ Collides H (Open.risk family) asked →
    ∀ G, Open.Closed asked log G → ∀ a C, (a,C) ∈ w.ours → G a C → C.package = P → ∀ kept, past.Keeps a kept →
      ∃ l : Spec.Life P.spec, l.me = a.val ∧ P.At asked (account a w.state) (.idle l.state) ∧ P.Tells asked l kept ∧ Φ l

/-- The way from a theorem about the specification to the bytecode. `traced` is easy to compute: it is true for a contract without
    `during`. For one with it all keys have to be words for certain, and a contract without a lock must not have a `receive`. -/
theorem Open.Certificate.obeys {P : Package} {init : Bytes} {need : Nat} {others : List (String × Child)}
    (certified : Open.Certificate (P.alone init need ++ others.map Prod.snd)) (traced : P.traced = true) {Φ : Spec.Life P.spec → Prop} (all : ∀ l, Φ l) :
    P.Obeys init need others Φ := by
  intro _ asked j log w _ past safe G closed a C mem inside same kept keeps
  subst same
  obtain ⟨l,me,at_,tells⟩ := certified.tells traced past safe closed mem inside keeps
  exact ⟨l,me,at_,tells,all l⟩

end Hence.Core

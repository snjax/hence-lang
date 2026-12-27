import Hence.Core.Theory.Deployed

/-!
The ether of a contract through its life. A source can promise that the contract has the ether for something. Here this becomes a sentence about a
history: the contract had what the source says after its creation and after each call from outside.

It says nothing about the moments while a call runs. In these moments others may come in, if the source opens a method with `during`.
Nor does it say how much ether there is before the next call. Between two calls the ether of a contract can only grow, because nobody else can
spend it, but that is an argument and not proved in this file.
-/
namespace Hence.Core
open EVM (Bytes Hash)
open World hiding Bytes
open World.Execution Storage Sound

/-- The ether that the contract has when this has ended. -/
def Open.Lasted.ether : Open.Lasted → Nat
  | .made (.birth _ o (some (.created k))) => k.ledger.balance o.me
  | .made (.child _ _ _ v) => v.after.ledger.balance v.fresh
  | .made _ => 0
  | .call v _ => v.result.pending.ledger.balance v.frame.owner

/-- The state after the creation, and the one after each call from outside. -/
def Spec.Life.states {p : Core.Spec} (h : Spec.Life p) : List Spec.State := h.first.state :: h.calls.map (·.result.state)

/-- Each state of the life with the ether that the contract had then. -/
inductive Package.Covered (P : Package) : List Spec.State → List Open.Lasted → Prop
  | nil : Covered P [] []
  | cons {s : Spec.State} {e : Open.Lasted} {ss : List Spec.State} {es : List Open.Lasted} (one : P.spec.Backs s e.ether)
      (rest : Covered P ss es) : Covered P (s :: ss) (e :: es)

section
variable {P : Package} [Hash] {asked : List Bytes}

theorem Package.Counts.covered {cs : List Spec.Call} {g : List Open.Lasted} (h : P.Counts asked cs g) :
    P.Covered (cs.map (·.result.state)) g := by
  induction h with
  | nil => exact .nil
  | cons _ state _ _ ih => exact .cons (state.covered _ rfl) ih

theorem Package.Tells.covered {h : Spec.Life P.spec} {kept : List Open.Lasted} (tells : P.Tells asked h kept) : P.Covered h.states kept := by
  obtain ⟨d,g,rfl,made,counts⟩ := tells
  refine .cons ?_ counts.covered
  cases made with
  | birth _ _ state => exact state.covered _ rfl
  | child _ _ state => exact state.covered _ rfl

/-- And it still has it, at the end of every history (`Package.Obeys`). -/
theorem Package.At.backed {x : Account} {s : Spec.State} (h : P.At asked x (.idle s)) : P.spec.Backs s x.balance := h.covered s rfl

end

namespace Spec

/-- What the source says as a number: `owes` reads it from a state. -/
theorem Backs.number {p : Core.Spec} {s : State} {n : Nat} (h : p.Backs s n) {o : Owed} (is : p.owes = some o) {e : Expr} (due : o.due = .value e)
    {owes : Nat} (reads : e.eval s nobody [] = some owes) : owes ≤ n := by
  have := h o is; rw [due] at this
  obtain ⟨m,same,le⟩ := this
  rw [reads] at same; cases same; exact le

/-- **Everybody can be paid at once.** If the source promises the ether for a sum over all accounts, then what any finite group of users has there
    adds up to at most this ether. This is `Solvent owed n`. -/
theorem Backs.users {p : Core.Spec} {s : State} {n : Nat} (h : p.Backs s n) {o : Owed} (is : p.owes = some o) {part : Expr}
    (due : o.due = .sum [.address] part) {owed : Nat → Nat} (reads : ∀ who, who < 2^160 → part.eval s nobody [who] = some (owed who)) :
    ∀ users : List Nat, users.Nodup → (∀ who ∈ users, who < 2^160) → (users.map owed).sum ≤ n := by
  intro users nd real
  have := h o is; rw [due] at this
  obtain ⟨f,m,each,adds,le⟩ := this
  have fits (who) (small : who < 2^160) : keysFit [.address] [who] := ⟨by simpa [Ty.has,Ty.bound] using small,trivial⟩
  have all := adds.le (users.map fun u => [u]) (nd.map _ fun a b ne e => ne (by simpa using e)) (by
    intro k m; obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m; exact fits u (real u mu))
  have same : (users.map fun u => [u]).map f = users.map owed := by
    rw [List.map_map]; refine List.map_congr_left fun u m => ?_
    have a := each [u] (fits u (real u m)); rw [reads u (real u m)] at a
    exact (Option.some.inj a).symm
  rw [same] at all; exact Nat.le_trans all le

end Spec
end Hence.Core

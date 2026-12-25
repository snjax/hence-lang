import Hence.Core.Sound.Calls

/-! Code that never asks for storage does the same whatever the storage holds.

A certificate speaks about accounts whose storage is what the specification says. The code of a library has no state, and
an account with this code can have been created by anybody and hold anything. Here it is compared with the same account
without any storage. -/
namespace Hence.Core.Sound
open EVM (Bytes Hash)
open World hiding Bytes
open World.Calls World.Execution

/-- The same world, but the storage and the transient storage of `me` are empty. -/
def blank (me : Address) (j : State) : State :=
  {j with ledger := {j.ledger with state := {j.ledger.state with
    current := fun a => if a = me then fun _ => 0 else j.ledger.state.current a
    transient := fun a => if a = me then fun _ => 0 else j.ledger.state.transient a}}}

/-- The same process in this world. -/
def blanked (me : Address) (p : Process) : Process := {p with journal := blank me p.journal}

def blankAction (me : Address) : Action → Action
  | .next q => .next (blanked me q)
  | a => a

/-- SLOAD, SSTORE, TLOAD and TSTORE. -/
def stores (op : Nat) : Bool := [0x54,0x55,0x5c,0x5d].contains op

variable {me : Address} {p q : Process} {j k : State}

theorem blank_advance {cost guard : Nat} {cpu : EVM.Frame} {k : State} :
    advance (blanked me p) cost guard cpu (blank me k) = blankAction me (advance p cost guard cpu k) := by
  unfold advance
  change (if p.env.gas < cost ∨ p.env.gas < guard ∨ cpu.stack.length > 1024 then _ else _) = _
  split <;> rfl

theorem blank_ite {c : Prop} [Decidable c] {a b : Action} :
    blankAction me (if c then a else b) = if c then blankAction me a else blankAction me b := by
  split <;> rfl

theorem blank_copy {source : Bytes} {dst src size : Nat} {rest : List Nat} {mem : Bool} :
    copy (blanked me p) source dst src size rest mem = blankAction me (copy p source dst src size rest mem) := by
  unfold copy
  dsimp only
  rw [blank_ite,← blank_advance]
  rfl

theorem blank_extra (plain : stores ((image p)[p.cpu.pc]?.getD 0).toNat = false) (alone : beginCall p = .unsupported)
    (alone' : beginCall (blanked me p) = .unsupported) : extra (blanked me p) = blankAction me (extra p) := by
  unfold extra
  dsimp only
  rw [alone,alone',show image (blanked me p) = image p from rfl,show (blanked me p).cpu = p.cpu from rfl]
  generalize ((image p)[p.cpu.pc]?.getD 0).toNat = op at *
  generalize p.cpu.stack = stack
  by_cases known : op ∈ [0x30,0x31,0x37,0x3b,0x3d,0x3e,0x42,0x47,0x5a,0x5c,0x5d,0x5e]
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at known
    rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases stack with _ | ⟨a,_ | ⟨b,_ | ⟨c,stack⟩⟩⟩ <;> first
        | rfl
        | exact absurd plain (by decide)
        | exact blank_advance (k := p.journal)
        | exact blank_advance (k := p.journal.touch _)
        | exact blank_copy
        | exact (blank_ite.trans (by rw [← blank_copy]; rfl)).symm
  · split <;> first
      | (simp_all; done)
      | (simp_all; rfl)

theorem patch_blank {s : EVM.Storage.State} : patch (blank me j) me {s with current := fun _ => 0} = blank me (patch j me s) := by
  have same : (fun a => if a = me then (fun _ => 0 : Nat → Nat) else if a = me then fun _ => 0 else j.ledger.state.current a) =
      fun a => if a = me then fun _ => 0 else if a = me then s.current else j.ledger.state.current a := by
    funext a; split <;> rfl
  unfold patch blank
  dsimp only
  rw [same]

/-- An action with another storage. -/
def sight (g : Nat → Nat) : EVM.Storage.Action → EVM.Storage.Action
  | .next c d f s => .next c d f {s with current := g}
  | a => a

variable [Hash]

theorem storage_blind {code : Bytes} {i : EVM.Input} {e : EVM.Storage.Env} {f : EVM.Frame} {s : EVM.Storage.State} {g : Nat → Nat}
    (plain : stores (code[f.pc]?.getD 0).toNat = false) :
    EVM.Storage.step code i e f {s with current := g} = sight g (EVM.Storage.step code i e f s) ∧
      ∀ c d b t, EVM.Storage.step code i e f s = .next c d b t → t.current = s.current := by
  unfold EVM.Storage.step
  cases EVM.step code i f with
  | next | halt | exception => exact ⟨rfl,fun _ _ _ _ h => by cases h <;> rfl⟩
  | unsupported =>
    dsimp only
    generalize (code[f.pc]?.getD 0).toNat = op at *
    unfold EVM.Storage.extra
    dsimp only
    generalize f.stack = stack
    split <;> first
      | exact absurd plain (by decide)
      | exact ⟨rfl,fun _ _ _ _ h => by cases h <;> rfl⟩
      | skip
    split
    · split
      · split
        · exact ⟨rfl,fun _ _ _ _ h => by cases h⟩
        · exact ⟨rfl,fun _ _ _ _ h => by cases h; rfl⟩
      · exact ⟨rfl,fun _ _ _ _ h => by cases h⟩
    · exact ⟨rfl,fun _ _ _ _ h => by cases h⟩

/-- One instruction that does not ask for storage. -/
theorem blank_step (own : p.env.owner = me) (plain : stores ((image p)[p.cpu.pc]?.getD 0).toNat = false)
    (alone : beginCall p = .unsupported) (alone' : beginCall (blanked me p) = .unsupported) :
    step (blanked me p) = blankAction me (step p) := by
  subst own
  unfold step
  change (match EVM.Storage.step (image p) (Pure.input p.env) (context p.journal p.env) p.cpu
      (project (blank p.env.owner p.journal) p.env.owner) with
    | .next cost guard b s => _ | .halt cost reverted data => _ | .exception => _ | .unsupported => _) = _
  have same : project (blank p.env.owner p.journal) p.env.owner = {project p.journal p.env.owner with current := fun _ => 0} := by
    unfold project blank
    simp
  have blind := (storage_blind (i := Pure.input p.env) (e := context p.journal p.env) (s := project p.journal p.env.owner)
    (g := fun _ => 0) plain).1
  rw [same,blind]
  cases EVM.Storage.step (image p) (Pure.input p.env) (context p.journal p.env) p.cpu (project p.journal p.env.owner) with
  | next cost guard b s =>
    refine Eq.trans ?_ (blank_advance (k := patch p.journal p.env.owner s))
    dsimp only [sight]
    refine congrArg (advance _ cost guard b) ?_
    exact patch_blank
  | halt cost reverted data =>
    change (if p.env.gas < cost then _ else _) = blankAction _ (if p.env.gas < cost then _ else _)
    split <;> rfl
  | exception => rfl
  | unsupported => exact blank_extra plain alone alone'

omit [Hash] in
private theorem advance_state {cost guard : Nat} {cpu : EVM.Frame} (h : advance p cost guard cpu k = .next q) :
    q.journal = k ∧ q.env.owner = p.env.owner := by
  unfold advance at h
  split at h
  · cases h
  · cases h; exact ⟨rfl,rfl⟩

omit [Hash] in
private theorem copy_state {source : Bytes} {dst src size : Nat} {rest : List Nat} {mem : Bool}
    (h : copy p source dst src size rest mem = .next q) : q.journal = p.journal ∧ q.env.owner = p.env.owner := by
  unfold copy at h
  dsimp only at h
  split at h
  · cases h
  · exact advance_state h

/-- It leaves the storage alone. -/
theorem blank_keeps (plain : stores ((image p)[p.cpu.pc]?.getD 0).toNat = false) (alone : beginCall p = .unsupported)
    (act : step p = .next q) : q.env.owner = p.env.owner ∧
      q.journal.ledger.state.transient = p.journal.ledger.state.transient := by
  unfold step at act
  split at act
  · have ⟨j,o⟩ := advance_state act
    exact ⟨o,by rw [j]; rfl⟩
  · split at act <;> cases act
  · cases act
  · unfold extra at act
    dsimp only at act
    rw [alone] at act
    generalize ((image p)[p.cpu.pc]?.getD 0).toNat = op at *
    split at act <;> first
      | exact absurd plain (by decide)
      | (have ⟨j,o⟩ := advance_state act; exact ⟨o,(congrArg (·.ledger.state.transient) j).trans rfl⟩)
      | (have ⟨j,o⟩ := copy_state act; exact ⟨o,by rw [j]⟩)
      | cases act
      | (split at act
         · cases act
         · have ⟨j,o⟩ := copy_state act; exact ⟨o,by rw [j]⟩)

end Hence.Core.Sound

import Hence.World.ExecutionOps

/-! Step facts shared by the static service checks. No recursive calls or
    assumptions on peers are needed for a local step, including refused calls. -/
namespace Hence.IR.Auto.ServiceReplay
open World World.Execution World.Calls
attribute [local irreducible] step

def Clears (p : Process) : Prop :=
  opcode p = 0x5d → ∀ x, p.cpu.stack[1]? = some x → x = 0

structure LocalEffects (p : Process) (s : State) : Prop where
  balance : s.ledger.balance = p.journal.ledger.balance
  transient : Clears p → ∀ a k, p.journal.ledger.state.transient a k = 0 →
    s.ledger.state.transient a k = 0

private theorem untouched {p : Process} {s : State} (b : s.ledger.balance = p.journal.ledger.balance)
    (t : s.ledger.state.transient = p.journal.ledger.state.transient) : LocalEffects p s :=
  ⟨b,fun _ _ _ zero => by rw [t]; exact zero⟩

theorem localEffects {p q : Process} (move : step p = .next q) : LocalEffects p q.journal := by
  have adv (cost guard cpu s) (h : Execution.advance p cost guard cpu s = .next q)
      (same : LocalEffects p s) : LocalEffects p q.journal := by
    unfold Execution.advance at h
    split at h <;> cases h
    exact same
  have cp (bs d src n rest) {mem : Bool} (h : copy p bs d src n rest mem = .next q) :
      LocalEffects p q.journal := by
    unfold copy at h
    dsimp only at h
    split at h <;> try contradiction
    exact adv _ _ _ _ h (untouched rfl rfl)
  have refused (h : beginCall p = .refused q) : LocalEffects p q.journal := by
    unfold beginCall at h
    dsimp only at h
    split at h <;> try contradiction
    unfold invoke at h
    dsimp only at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> cases h
    exact untouched rfl rfl
  unfold step at move
  split at move
  · exact adv _ _ _ _ move (untouched rfl rfl)
  · split at move <;> contradiction
  · contradiction
  · unfold extra at move
    dsimp only at move
    split at move <;> first | exact adv _ _ _ _ move (untouched rfl rfl) | exact cp _ _ _ _ _ move | contradiction | skip
    all_goals split at move <;> first
      | exact adv _ _ _ _ move (untouched rfl rfl)
      | exact cp _ _ _ _ _ move
      | (refine adv _ _ _ _ move ⟨rfl,?_⟩
         intro clear a k zero
         simp only [writeTransient]
         split
         · exact clear (by assumption) _ (by rw [show p.cpu.stack = _ from by assumption]; rfl)
         · exact zero)
      | contradiction
      | cases move; apply refused; assumption

end Hence.IR.Auto.ServiceReplay

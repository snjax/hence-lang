import Hence.World.LocalCreatePath
import Hence.World.Reject

/-! Fixed-cost, journal-preserving cuts in a frame with CREATE and CALL.
    The ordinary step rules apply outside CREATE. The continuation keeps
    the full LocalCreate interpreter, including subsequent creations. -/
namespace Hence.World.Execution.LocalCreate
open EVM

variable [H : EVM.Hash]

variable {code mem : Bytes} {a b fuel : Nat} {p : Process} {entry : State}
    {u v : EVM.Frame}

theorem localStep {p : Process} (op : opcode p ≠ 0xf0) :
    LocalCreate.step p = Execution.step p := by
  rw [LocalCreate.step,ite_eq_right]
  intro bad
  apply op
  rw [opcode,bad]
  rfl

/-- Journal-preserving cut point for the CREATE interpreter. The continuation
    is only needed when the entire prefix is funded. -/
def Segment (p : Process) (cost : Nat) (cpu : EVM.Frame) : Prop :=
  ∀ ⦃entry fuel result⦄, p.env.gas < fuel →
    (cost ≤ p.env.gas → ∀ n, p.env.gas - cost < n →
      LocalCreate.drive entry n (next p cost cpu p.journal) = result) →
    LocalCreate.drive entry fuel p =
      if p.env.gas < cost then some ⟨entry,.exception,0,p.observations⟩ else result

theorem Segment.pure (path : EVM.Path code (World.Pure.input p.env) u a v)
    (img : image p = code) (cpu : p.cpu = u) : Segment p a v :=
  fun ⦃_ _ _⦄ room tail => LocalCreate.drive_pure path _ p img rfl cpu room tail

theorem Segment.trans (s : Segment p a u) (t : Segment (next p a u p.journal) b v) :
    Segment p (a+b) v := by
  intro j n result room tail
  refine (s (result := if p.env.gas - a < b then some ⟨j,.exception,0,p.observations⟩ else result)
    room ?_).trans ?_
  · intro paid m bound
    apply t bound
    simp only [next,Nat.sub_sub]
    intro enough k space
    exact tail (by omega) k space
  · by_cases low : p.env.gas < a
    · rw [ite_eq_left low, ite_eq_left (show p.env.gas < a+b by omega)]
    · rw [ite_eq_right low]
      split <;> split <;> first | rfl | omega

theorem Segment.revert {d : Nat} {xs : List Nat} (s : Segment p a ⟨d,xs,mem⟩)
    (deny : Gate.Deny (image p) d) (width : xs.length ≤ 1022) (room : p.env.gas < fuel) :
    LocalCreate.drive entry fuel p = Gate.rejected entry p (a+5) := by
  have full := s.trans (Segment.pure (p := next p a ⟨d,xs,mem⟩ p.journal)
    (deny.path _ xs mem width) rfl rfl)
  unfold Gate.rejected
  apply full room
  rintro _ (_|n) bound
  · omega
  let q := next p (a+5) ⟨d+3,0::0::xs,mem⟩ p.journal
  have stop : EVM.step (image q) (World.Pure.input q.env) q.cpu = .halt 0 true [] := by
    change EVM.step (image p) _ ⟨d+3,0::0::xs,mem⟩ = _
    simp only [EVM.step,deny.revert]
    rfl
  have op : opcode q ≠ 0xf0 := by
    change ((image p)[d+3]?.getD 0).toNat ≠ _
    rw [deny.revert]
    decide
  change LocalCreate.drive entry (n+1) q = _
  rw [LocalCreate.drive, localStep op, halt_pure stop (Nat.zero_le _)]
  rfl

theorem Segment.single (op : opcode p ≠ 0xf0)
    (action : Execution.step p = advance p a 0 v p.journal)
    (pos : 0 < a) (width : v.stack.length ≤ 1024) : Segment p a v := by
  rintro j (_|n) result room tail
  · omega
  rw [LocalCreate.drive, localStep op, action, advance]
  by_cases low : p.env.gas < a
  · rw [ite_eq_left low, ite_eq_left (.inl low)]
    rfl
  · rw [ite_eq_right low, ite_eq_right (by simp [low, Nat.not_lt.mpr width])]
    exact tail (by omega) n (by omega)

end Hence.World.Execution.LocalCreate

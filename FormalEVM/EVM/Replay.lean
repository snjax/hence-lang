import FormalEVM.EVM.Machine

namespace FormalEVM.EVM

/-- A path certificate for instructions that cannot inspect remaining gas.
    Branches can be split before the gas parameter is introduced. -/
structure Bill where
  cost : Nat
  reverted : Bool
  data : Bytes
  deriving DecidableEq, Repr

def Bill.settle (b : Bill) (gas : Nat) : Result :=
  if gas < b.cost then .exception else .done b.reverted b.data (gas-b.cost)

/-- A failed search has no semantic meaning. Stack and positive step costs
    are checked even when the proof generator has supplied a bad bound. -/
def replay (code : Bytes) (i : Input) : Nat → Nat → Frame → Option Bill
  | 0, _, _ => none
  | n+1, paid, f =>
    match step code i f with
    | .next c f' =>
      if c = 0 ∨ f'.stack.length > 1024 then none else replay code i n (paid+c) f'
    | .halt c r data => some ⟨paid+c,r,data⟩
    | _ => none

theorem replay_sound {code : Bytes} {i : Input} {n paid : Nat} {f : Frame} {b : Bill}
    (cert : replay code i n paid f = some b) :
    paid ≤ b.cost ∧ ∀ fuel gas, gas < fuel →
      drive code i fuel gas f = b.settle (gas+paid) := by
  induction n generalizing f paid with
  | zero => contradiction
  | succ n ih =>
    rw [replay] at cert
    cases h : step code i f <;> rw [h] at cert
    case next c f' =>
      dsimp only at cert
      split at cert
      · contradiction
      next ok =>
        obtain ⟨bound, rest⟩ := ih cert
        refine ⟨by omega, ?_⟩
        rintro (_|fuel) gas lim
        · omega
        simp only [drive,h]
        split
        · rw [Bill.settle, ite_eq_left (by omega)]
        next enough =>
          rw [rest fuel (gas-c) (by omega), show gas-c+(paid+c) = gas+paid by omega]
    case halt c r data =>
      cases cert
      refine ⟨by simp, ?_⟩
      rintro (_|fuel) gas lim
      · omega
      rw [drive,h,Bill.settle]
      simp only [Nat.add_comm paid c, Nat.add_lt_add_iff_right, Nat.add_sub_add_right]
    all_goals contradiction

theorem verified {code : Bytes} {i : Input} {n : Nat} {b : Bill}
    (cert : replay code i n 0 {} = some b) (gas : Nat) :
    run code i gas = b.settle gas :=
  (replay_sound cert).2 (gas+1) gas (Nat.lt_succ_self _)

end FormalEVM.EVM

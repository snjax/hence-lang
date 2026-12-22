import Hence.IR.Auto.Remote.Fault

/-! Backward gas accounting for checked calls with preallocated memory.
The local stretch pays its price and may also have a higher threshold (SSTORE).
For GAS followed by a zero-value call, only the child's minimum must fit in
the 63/64 grant. Unused gas is available for the ABI guard and the tail. -/
namespace Hence.IR.Auto.FrameProof.Remote.Reserve
open World World.Execution DSL.Fixed

/-- Smallest available gas for a child grant of at least `threshold`. -/
def inverse (threshold : Nat) := threshold + (threshold - 1) / 63

theorem inverse_iff {threshold available : Nat} :
    inverse threshold ≤ available ↔ threshold ≤ available - available / 64 := by
  unfold inverse
  omega

/-- `spend` bounds gas consumed, independently of the required grant.
For a cold target the access fee including the GAS opcode is 2602. -/
def call (fee threshold spend guardFee tail : Nat) :=
  fee + max (inverse threshold) (spend + guardFee + tail)

def localCost (cost need tail : Nat) := max need (cost + tail)

variable {p : Process} {target : Address} {gas fee threshold spend guardFee tail cost need : Nat}

theorem call_iff :
    call (StaticRead.fee p target) threshold spend guardFee tail ≤ p.env.gas ↔
    threshold ≤ StaticRead.grant p target ∧
      StaticRead.fee p target + spend + guardFee + tail ≤ p.env.gas := by
  have pos := Balance.fee_pos p target
  have fwd : StaticRead.grant p target = p.env.gas - StaticRead.fee p target -
      (p.env.gas - StaticRead.fee p target) / 64 := by
    unfold StaticRead.grant Balance.grant Calls.forwarded
    exact Nat.min_eq_right (by omega)
  rw [fwd,←inverse_iff]
  unfold call
  omega

theorem cold (p : Process) (target : Address) :
    StaticRead.fee p target ≤ 2602 := by
  unfold StaticRead.fee Balance.fee
  split <;> decide

theorem sufficient (charge : StaticRead.fee p target ≤ fee)
    (budget : call fee threshold spend guardFee tail ≤ p.env.gas) :
    threshold ≤ StaticRead.grant p target ∧
      StaticRead.fee p target + spend + guardFee + tail ≤ p.env.gas :=
  call_iff.mp (Nat.le_trans (Nat.add_le_add_right charge _) budget)

theorem local_iff : localCost cost need tail ≤ gas ↔
    need ≤ gas ∧ cost ≤ gas ∧ tail ≤ gas - cost := by unfold localCost; omega

theorem localPaid {j : State} {obs : List Observation} {pay : Payment}
    (budget : localCost cost need tail ≤ gas) :
    debit j obs cost need pay gas = pay (gas-cost) ∧ tail ≤ gas-cost :=
  ⟨ite_eq_right (Nat.not_lt.mpr (local_iff.mp budget).1), (local_iff.mp budget).2.2⟩

/-- A schedule can use conservative bounds for the local path and child,
and still spend exactly what the EVM debits. -/
theorem enough {a : Outcome} {args : EVM.Bytes} (rest : List Nat)
    (ran : run (StaticRead.entry p target) (StaticRead.child p target args) = some a)
    (paid : StaticRead.fee p target + spend + guardFee + tail ≤ p.env.gas)
    (spent : StaticRead.grant p target - a.gasLeft ≤ spend) :
    guardFee + tail ≤ (StaticRead.finish p target args rest a).env.gas := by
  rw [StaticRead.exactGas ran]
  omega


/-- A sufficient funding certificate for an entire suffix. The desired
receipt predicate can include the returned bytes and the final journal. -/
def Runs (pay : Payment) (budget : Nat) (Q : Outcome → Prop) (success : Bool := true) : Prop :=
  ∀ gas, budget ≤ gas → ∃ o, pay gas = some o ∧ o.exit.success = success ∧ Q o

variable {j : State} {obs : List Observation} {pay : Payment} {Q : Outcome → Prop}

theorem Runs.prepend {success : Bool} (h : Runs pay tail Q success) :
    Runs (debit j obs cost need pay) (localCost cost need tail) Q success := by
  intro gas budget
  obtain ⟨eq,saved⟩ := localPaid (j := j) (obs := obs) (pay := pay) budget
  rw [eq]
  exact h _ saved

theorem Runs.returned {raw : EVM.Bytes} {post : State}
    (h : ∀ gas, Q ⟨post,.returned raw,gas,obs⟩) :
    Runs (debit j obs cost need (fun gas => some ⟨post,.returned raw,gas,obs⟩))
      (localCost cost need 0) Q :=
  Runs.prepend (fun _ _ => ⟨_,rfl,rfl,h _⟩)

theorem Runs.weaken {upper : Nat} {success : Bool} (h : Runs pay tail Q success) (bound : tail ≤ upper) :
    Runs pay upper Q success := fun g paid => h g (Nat.le_trans bound paid)

end Hence.IR.Auto.FrameProof.Remote.Reserve

import FormalEVM.IR.Auto.Remote.Reserve
import FormalEVM.World.Balance
import FormalEVM.World.GateFinish
import FormalEVM.Market.Exact.Meter

/-! Backwards metering of a continuation, independent of the price kernel.
    An unpriced child only guarantees the EIP-150 residual. -/
namespace FormalEVM.IR.Auto
namespace ServiceQuotes

/-- `some (need, spend)` separates the minimum child grant from an upper
    bound on the child's **consumption**. `none` permits arbitrary consumption. -/
abbrev ChildBudget := Option (Nat × Nat)

end ServiceQuotes

namespace ServiceSwapGas
open EVM World.Execution
open World hiding Bytes
open FrameProof.Remote
open ServiceQuotes (ChildBudget)
set_option maxRecDepth 16000
set_option maxHeartbeats 600000

structure Limits where
  query : ChildBudget := none
  transfer : ChildBudget := none

def Limits.bounded (c : Limits) := c.query.isSome ∧ c.transfer.isSome

/-- For each metered role the child may use at most the specified amount
    whenever the minimum grant is met. Nested observations of the same
    kind at the token address are also subject to this condition. -/
def Covers (b : ChildBudget) (x : Observation) : Prop :=
  b.isSome → (b.getD (0,0)).1 ≤ x.frame.gas →
    x.frame.gas - x.gasLeft ≤ (b.getD (0,0)).2

def Limits.tracks (c : Limits) (t : Address) (xs : List Observation) : Prop :=
  ∀ x ∈ xs, x.frame.owner = t →
    (x.kind = .staticCall → Covers c.query x) ∧ (x.kind = .call 0 → Covers c.transfer x)

/-- Sufficient funding for the parent, not a promise of successful
    settlement. With both costs bounded it also bounds gas consumed. -/
def Funded (c : Limits) (t : Address) (p : Process) (cap : Nat) (result : Option Outcome) : Prop :=
  ∀ o, result = some o → ∃ xs, o.observed = p.observations ++ xs ∧
    (c.tracks t xs → p.env.readOnly = false → cap ≤ p.env.gas →
      (o.exit = .reverted [] ∨ ∃ data, o.exit = .returned data) ∧
      (c.bounded → p.env.gas ≤ o.gasLeft + cap))

variable {c : Limits} {j : State} {p q : Process} {t to : Address}
  {cap tail fee : Nat} {result : Option Outcome}

theorem Funded.advance (h : Funded c t q tail result)
    (added : List Observation)
    (seen : q.observations = p.observations ++ added)
    (write : q.env.readOnly = p.env.readOnly)
    (paid : c.tracks t added → cap ≤ p.env.gas →
      tail ≤ q.env.gas ∧ (c.bounded → p.env.gas + tail ≤ q.env.gas + cap)) :
    Funded c t p cap result := by
  intro o ran
  obtain ⟨xs,obs,post⟩ := h o ran
  refine ⟨added ++ xs,by rw [obs,seen,List.append_assoc],fun tracks rw gas => ?_⟩
  have a : c.tracks t added := fun x mem => tracks x (List.mem_append_left _ mem)
  have b : c.tracks t xs := fun x mem => tracks x (List.mem_append_right _ mem)
  obtain ⟨enough,used⟩ := paid a gas
  obtain ⟨done,spent⟩ := post b (write.trans rw) enough
  exact ⟨done,fun known => by have := used known; have := spent known; omega⟩

theorem Funded.localStep (h : Funded c t q tail result)
    (seen : q.observations = p.observations) (write : q.env.readOnly = p.env.readOnly)
    (cost : p.env.gas ≤ q.env.gas + fee) (enough : fee + tail ≤ cap) :
    Funded c t p cap result :=
  h.advance [] (by rw [List.append_nil,seen]) write (by
    intro _ paid; exact ⟨by omega,fun _ => by omega⟩)

theorem stopped (h : p.env.readOnly = true ∨ p.env.gas < cap) :
    Funded c t p cap (some ⟨j,.exception,0,p.observations⟩) := by
  intro o ran
  cases ran
  exact ⟨[],(List.append_nil _).symm,fun _ rw paid => by simp [rw, Nat.not_lt.mpr paid] at h⟩

theorem denied (le : fee ≤ cap) :
    Funded c t p cap (Gate.rejected j p fee) := by
  unfold Gate.rejected
  split
  · exact stopped (.inr (by omega))
  intro o ran
  cases ran
  exact ⟨[],(List.append_nil _).symm,fun _ _ _ =>
    ⟨.inl rfl,fun _ => by dsimp only; omega⟩⟩

theorem returned {s : State} {data : Bytes} (le : fee ≤ cap) :
    Funded c t p cap (Gate.finalResult j p fee s (.returned data)) := by
  unfold Gate.finalResult
  split
  · exact stopped (.inr (by omega))
  intro o ran
  cases ran
  exact ⟨[],(List.append_nil _).symm,fun _ _ _ =>
    ⟨.inr ⟨_,rfl⟩,fun _ => by dsimp only; omega⟩⟩

theorem low (le : fee ≤ cap) (h : Funded c t p cap result) :
    Funded c t p cap (Market.Exact.low j p fee result) := by
  unfold Market.Exact.low
  split
  · exact stopped (.inr (by omega))
  exact h

/-- Cold GAS + CALL or STATICCALL, for pre-allocated buffers and zero
    value. The EIP-150 residual alone suffices in the unpriced case. -/
def launch (b : ChildBudget) (tail : Nat) :=
  match b with
  | none => 2602 + 64 * tail
  | some (need,spend) => Reserve.call 2602 need spend 0 tail

theorem launch_min (b : ChildBudget) (tail : Nat) :
    2602 + tail ≤ launch b tail := by
  cases b <;> simp only [launch,Reserve.call] <;> omega

theorem afterLaunch {b : ChildBudget} {x : Observation}
    (grant : x.frame.gas = Balance.grant p t)
    (left : q.env.gas = p.env.gas - Balance.fee p t - Balance.grant p t + x.gasLeft)
    (known : c.bounded → b.isSome) (meter : Covers b x)
    (paid : launch b tail ≤ p.env.gas) :
    tail ≤ q.env.gas ∧ (c.bounded → p.env.gas + tail ≤ q.env.gas + launch b tail) := by
  have cold : Balance.fee p t ≤ 2602 := Reserve.cold p t
  cases b with
  | none =>
    refine ⟨?_,fun h => by have := known h; contradiction⟩
    have fwd : Balance.grant p t ≤ p.env.gas - Balance.fee p t -
        (p.env.gas - Balance.fee p t) / 64 := Nat.min_le_right _ _
    simp only [launch] at paid
    omega
  | some pair =>
    obtain ⟨need,spend⟩ := pair
    obtain ⟨funds,room⟩ := Reserve.sufficient (p:=p) (target:=t)
      (threshold:=need) (spend:=spend) (guardFee:=0) (tail:=tail) cold paid
    have used : x.frame.gas - x.gasLeft ≤ spend := meter rfl (grant.symm ▸ funds)
    change Balance.fee p t + spend + 0 + tail ≤ p.env.gas at room
    simp only [launch,Reserve.call]
    exact ⟨by omega,fun _ => by omega⟩

theorem Funded.weaken (h : Funded c t p tail result) (le : tail ≤ cap) :
    Funded c t p cap result :=
  h.localStep (fee:=0) rfl rfl (by omega) (by omega)

end ServiceSwapGas

namespace ServicePeerGas
open EVM World.Execution ServiceSwapGas
open World hiding Bytes

variable {c : Limits} {j : State} {p q : Process} {t : Address} {tail fee : Nat} {result : Option Outcome}

def guard (tail : Nat) := max 32 (27 + tail)

/-- Lift a continuation-local assumption on the actual returned trace.
    A failing prefix may bypass the continuation altogether. -/
theorem underTimed {P : Option Outcome → Prop} (h : P result → Funded c t q tail result)
    (seen : q.observations = p.observations)
    (write : q.env.readOnly = p.env.readOnly)
    (cost : q.env.gas = p.env.gas - fee) :
    P (Market.Exact.low j p fee result) →
    Funded c t p (fee+tail) (Market.Exact.low j p fee result) := by
  unfold Market.Exact.low
  split
  · exact fun _ => stopped (.inr (by omega))
  exact fun ok => (h ok).localStep (fee:=fee) seen write (by omega) (Nat.le_refl _)

end ServicePeerGas
end FormalEVM.IR.Auto

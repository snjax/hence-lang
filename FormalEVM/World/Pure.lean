import FormalEVM.World.Dependency
import FormalEVM.EVM.Replay

/- Adapter for an already-entered pure callee. The caller is responsible
   for call overhead, depth, value transfer and gas forwarding. -/
namespace FormalEVM.World.Pure

variable {S O : Type}

def input (f : Frame) : EVM.Input := ⟨f.data, f.value⟩

/-- Unsupported execution cannot discharge Total. -/
def observed (s : S) : EVM.Result → Option (Attempt S O)
  | .done rev data left => some ⟨s, if rev then .reverted data else .returned data, left, []⟩
  | .exception => some ⟨s, .exception, 0, []⟩
  | .unsupported => none

def machine (atCode : S → Address → Bytes) : Machine S O where
  code := atCode
  run code s f a := observed s (EVM.run code (input f) f.gas) = some a

def expected (b : EVM.Bill) (s : S) (gas : Nat) : Attempt S O :=
  if gas < b.cost then ⟨s, .exception, 0, []⟩
  else ⟨s, if b.reverted then .reverted b.data else .returned b.data, gas - b.cost, []⟩

def spec (quote : EVM.Input → EVM.Bill) : Rule S O :=
  fun s f a => a = expected (quote (input f)) s f.gas

theorem observe_settle (s : S) (b : EVM.Bill) (gas : Nat) :
    observed s (b.settle gas) = some (expected (O := O) b s gas) := by
  unfold EVM.Bill.settle expected
  split <;> rfl

theorem unchanged {quote : EVM.Input → EVM.Bill} {s : S} {f : Frame} {a : Attempt S O}
    (h : spec quote s f a) : a.finish s = s ∧ a.observed = [] := by
  unfold spec at h
  subst a
  unfold expected
  split <;> simp [Attempt.finish]

theorem certificate {image : Bytes} {quote : EVM.Input → EVM.Bill}
    (body : ∀ i gas, EVM.run image i gas = (quote i).settle gas)
    {atCode : S → Address → Bytes} {domain : Domain S}
    (installed : ∀ s f, domain s f → atCode s f.codeAt = image) :
    Certified (machine (O := O) atCode) domain image (spec quote) := by
  refine ⟨installed, ?_, ?_⟩
  · intro s f _
    exact ⟨_, by unfold machine; dsimp; rw [body, observe_settle]⟩
  · intro s f a _ step
    change observed s (EVM.run image (input f) f.gas) = some a at step
    rw [body, observe_settle] at step
    exact (Option.some.inj step).symm

/-- Covers all frame inputs, callers, static flags, gas, values and states.
    The premise restricts only the code address and its installed image. -/
theorem atTarget {image : Bytes} {quote : EVM.Input → EVM.Bill}
    (body : ∀ i gas, EVM.run image i gas = (quote i).settle gas)
    {atCode : S → Address → Bytes} {target : Address}
    (installed : ∀ s, atCode s target = image) :
    Certified (machine (O := O) atCode) (fun _ f => f.codeAt = target) image (spec quote) :=
  certificate body (fun s _ h => congrArg (atCode s) h |>.trans (installed s))

end FormalEVM.World.Pure

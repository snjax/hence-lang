import Hence.DSL.Fixed.StrictCalls

namespace TestStrictCalls
open Hence.DSL.Fixed
def quote : Header := ⟨"read",[],[.scalar .uint],true⟩
def send : Header := ⟨"send",[.scalar .uint],[.scalar .bool],false⟩
def settle (pay : Nat → Nat) : Flow Unit :=
  .call ⟨1, quote, []⟩ fun
    | .returned [n] => if n < 2^256 then
        .call ⟨2, send, [pay n]⟩ fun | .returned [1] => .done () | _ => .fail
      else .fail
    | _ => .fail
example : Flow.StrictCalls (fun q => q.target ≤ 2) (settle id) := by
  refine ⟨by decide, rfl, rfl, fun n _ => ?_⟩
  dsimp only
  split
  next h =>
    refine ⟨Nat.le_refl 2,?_, rfl, fun m ack => ?_⟩
    · exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true h,rfl⟩
    · change false = true ∨ m = 1 at ack
      rw [ack.resolve_left (by decide)]; trivial
  · trivial

-- The read may yield the largest word. Adding one invalidates the next ABI call.
example : ¬ Flow.StrictCalls (fun _ => True) (settle (·+1)) := by
  intro p
  have h := p.2.2.2 (2^256-1) (.inl rfl)
  exact (by decide : send.accepts [2^256-1+1] ≠ true) h.2.1

end TestStrictCalls

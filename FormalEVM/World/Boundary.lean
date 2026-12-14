import FormalEVM.World.Phase
import FormalEVM.World.Pure

namespace FormalEVM.World

/-- This identifies the authority for callbacks with the evaluated target.
    The callee always sees the immediate owner as its sender, including a self-call. -/
theorem Wire.transport {ids i ctx parent gas f}
    (h : Wire.frame ids i ctx parent gas = some f) :
    i.target.eval ctx = some f.codeAt.val ∧ f.owner = f.codeAt ∧
    f.sender = parent.owner ∧ f.gas = gas ∧ f.value = 0 ∧
    f.readOnly = (if i.method.mutability == .nonpayable then parent.readOnly else true) ∧
    ∃ vs bs, DSL.wireArgs ctx i.method.inputs i.args = some vs ∧
      arguments i.method.inputs vs = some bs ∧
      f.data = pack 4 (ids i.method.canonical).val ++ bs := by
  unfold frame request at h
  cases targ : i.target.eval ctx with
  | none => simp [targ] at h
  | some dest =>
    by_cases fit : dest < 2^160
    · cases args : DSL.wireArgs ctx i.method.inputs i.args with
      | none => simp [targ, args] at h
      | some vs =>
        cases bytes : arguments i.method.inputs vs with
        | none => simp [targ, args, bytes] at h
        | some bs =>
          cases mode : i.method.mutability <;>
            simp [targ, fit, args, bytes, mode, Frame.child] at h <;>
            subst f <;> simp [bytes]
    · simp [targ, fit] at h

namespace Wire

/-- The DSL records a coarse external outcome. The physical exit data and
    gas remain available in the machine relation for stricter requirements. -/
def Decoded.reply : Decoded → DSL.Reply
  | .value n => .returned n
  | .malformed _ | .empty => .malformed
  | .reverted _ | .exception | .refused => .reverted

theorem reply_fits {ty e n} (h : (decode ty e).reply = .returned n) :
    ty.fits n = true := by
  cases e <;> simp only [decode] at h
  case returned bs =>
    generalize EVM.read 32 bs = x at h
    split at h
    · subst ty; cases h; rfl
    · split at h
      · contradiction
      · split at h
        · contradiction
        · split at h
          · simp only [Decoded.reply, DSL.Reply.returned.injEq] at h; rw [← h]; assumption
          · contradiction
  all_goals contradiction

def resume (dsl : DSL.Frame) (i : DSL.Interaction) (target : Nat) (vs : List Nat)
    (r : DSL.Reply) : DSL.Frame :=
  let next := {dsl with trace := dsl.trace ++ [DSL.Effect.call target i.method vs i.dependency i.policy r]}
  match r with
  | .returned n => {next with responses := next.responses ++ [n]}
  | _ => {next with stopped := some .empty}

/-- Every actual exit supplies a DSL replay witness with the very same
    target, signature, arguments, dependency, policy and ordered response. -/
theorem interact {ids i ctx parent gas f} (h : frame ids i ctx parent gas = some f)
    (e : Exit) (dsl : DSL.Frame) :
    ∃ vs bs, arguments i.method.inputs vs = some bs ∧
      f.data = pack 4 (ids i.method.canonical).val ++ bs ∧
      let r := (decode i.method.output e).reply
      ({dsl with pending := r :: dsl.pending}).interact ctx i =
        some (resume dsl i f.codeAt.val vs r) := by
  obtain ⟨targ, _, _, _, _, _, vs, bs, args, layout, data⟩ := transport h
  have target : i.target.output .address ctx = some f.codeAt.val := by
    simp [DSL.Expr.output, targ, DSL.Ty.fits, f.codeAt.isLt]
  refine ⟨vs, bs, layout, data, ?_⟩
  dsimp only
  cases hr : (decode i.method.output e).reply with
  | returned n =>
    simp [DSL.Frame.interact, target, args, reply_fits hr, resume]
  | _ => simp [DSL.Frame.interact, target, args]; rfl

end Wire

theorem Phase.preserves_closed {S Snap : Type} {p : Phase.Config S Snap}
    (lock : p.policy = .closed) (valid : S → Prop) : Phase.Preserves p valid := by
  rintro _ _ _ _ _ _ ⟨_, h, _⟩
  simp [lock] at h

/-- Pure bytecode has an empty episode, even on out-of-gas and revert. -/
theorem Pure.models {W S Snap : Type} (p : Phase.Config S Snap)
    (state : W → S) {quote : EVM.Input → EVM.Bill}
    {w f a} (h : Pure.spec (S := W) (O := Phase.Event) quote w f a) :
    Phase.Models p state id w f a := by
  unfold Pure.spec at h
  subst a
  refine ⟨.empty, ?_⟩
  unfold Pure.expected
  split <;> rfl

/-- The caller chooses its protected state, one coherent snapshot for all
    views and the logical effect of each explicitly declared callback. -/
structure Boundary (W S Snap : Type) where
  state : W → S
  snapshot : Snap
  read : Snap → Phase.Query → Option Nat
  callback : String → S → Phase.Query → Option (S × Nat)

namespace Boundary

variable {W S Snap : Type} (b : Boundary W S Snap)

def config (i : DSL.Interaction) (parent f : Frame) : Phase.Config S Snap :=
  ⟨parent.owner, f.codeAt, if f.readOnly then .closed else i.policy, b.snapshot, b.read, b.callback⟩

theorem callback_origin {ids i ctx parent gas f q phase}
    (h : Wire.frame ids i ctx parent gas = some f)
    (ok : Phase.Permits (b.config i parent f) q phase) :
    ∃ names, i.policy = .callback names phase ∧ q.owner = parent.owner ∧
      i.target.eval ctx = some q.sender.val ∧ q.method ∈ names ∧
      f.readOnly = false ∧ q.readOnly = false := by
  obtain ⟨names, policy, owner, sender, rw, method⟩ := ok
  cases ro : f.readOnly with
  | true => simp [config, ro] at policy
  | false =>
    exact ⟨names, by simpa [config, ro] using policy, owner,
      by rw [sender]; exact (Wire.transport h).1, method, rfl, rw⟩

/-- All dependencies share one connection to the protected interface. The
    bridge must be proved on the actual machine, even in ABI-only mode.
    The continuation may use only the selected summary of the callee. -/
theorem handoff {ids i ctx parent gas f}
    (prepared : Wire.frame ids i ctx parent gas = some f)
    {m : Machine W Phase.Event} {domain : Domain W} {r : Registry W Phase.Event}
    (checked : Evidence m domain r i.dependency) (env : Assumptions m domain r i.dependency)
    {w : W} (active : domain w f)
    {valid : S → Prop} (entry : valid (b.state w))
    (hook : Phase.Preserves (b.config i parent f) valid)
    (bridge : ∀ a, m.step w f a → Phase.Models (b.config i parent f) b.state id w f a)
    {post : W → Wire.Decoded → Prop}
    (cont : ∀ a, summary r i.dependency w f a →
      post (a.finish w) (Wire.decode i.method.output a.exit)) :
    i.target.eval ctx = some f.codeAt.val ∧
    (∃ a, m.step w f a) ∧
    ∀ a, m.step w f a →
      post (a.finish w) (Wire.decode i.method.output a.exit) ∧
      valid (b.state (a.finish w)) ∧
      ∀ e ∈ a.observed, Phase.Consistent (b.config i parent f) e := by
  obtain ⟨total, cover⟩ := discharge m domain r i.dependency checked env
  refine ⟨(Wire.transport prepared).1, total w f active, ?_⟩
  intro a step
  exact ⟨cont a (cover w f a active step),
    Phase.observed _ hook entry (bridge a step)⟩

end Boundary

end FormalEVM.World

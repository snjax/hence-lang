import FormalEVM.IR.Auto.KernelReplay

/-! Symbolic calldata shared by the DSL decoder and all dynamic paths.
Only the word bound is assumed. In particular no argument is assumed
canonical, since the runtime can reject it with a fused range check. -/
namespace FormalEVM.IR.Auto.FrameProof
open EVM DSL.Fixed

namespace Query

def predicts {σ : Type} (slots : Reads σ) (d : Endpoint σ) (a : σ)
    (ctx : Context) (w : Nat → Nat) (s : Storage.State) : WP.Post :=
  fun rev data t =>
    let out := d.admit a ctx (arguments d.header w)
    if rev then data = [] ∧ t = s ∧ out = .fail
    else ∃ x, x < modulus ∧ data = write 32 x ∧
      t = (slots a ctx).foldl Storage.State.touch s ∧ out = .done {state := a, values := [x]}

theorem arbitrary {σ : Type} {slots : Reads σ} {d : Endpoint σ} {a : σ} {ctx : Context}
    {i : Input} {s : Storage.State} {e : Storage.Env} {time : Nat} {tr : Query.Trace}
    (proof : ∀ w : Nat → Nat, (∀ n, w n < 2^256) →
      tr.eval w i e time s (predicts slots d a ctx w s) [] s) :
    tr.eval (WP.words i) i e time s (Agrees slots d a ctx i s) [] s :=
  proof _ (fun _ => EVM.read_lt 32 _)

end Query

macro "replay_views" "[" inv:ident,* "]" "using" "[" ops:ident,* "]"
    "model" "[" rules:ident,* "]" : tactic => `(tactic|
  (repeat
     apply addWrite
     · intro j f a s ready
       obtain ⟨fits,bounds⟩ := ready
       apply Query.arbitrary
       intro w word
       rw [expand fits]
       simp only [modulus,$[$inv:ident],*] at bounds
       simp (config := {maxSteps := 300000}) [Query.Trace.eval, WP.Op.exec,
         Checked.Plain.word, Proof.xor_zero, Proof.flag_zero, Storage.State.touch, overlay,
         Kernel.eval, timeBound, -Nat.not_lt, ← Nat.not_lt, $[$ops:ident],*]
       simp (config := {contextual := true, maxSteps := 300000}) [
         Query.predicts, World.Execution.context, Storage.State.touch, Atom.accepts, Field.layout,
         Endpoint.admit, query, Header.accepts, Header.layout, DSL.Fixed.accepts,
         applyArgs, DSL.Fixed.require, Bind.bind, Pure.pure, DSL.Fixed.Flow.bind,
         arguments, List.range_succ, Surface.message, modulus, Field.decode, Atom.decode,
         word, -Nat.not_lt, ← Nat.not_lt, $[$rules:ident],*]
       repeat' first | apply And.intro | intro
       all_goals first | omega | (
         refine ⟨_,?_,rfl,?_⟩
         · omega
         repeat' first | rfl | (split <;> try omega) | simp [DSL.Fixed.Flow.bind])
   exact True.intro))

end FormalEVM.IR.Auto.FrameProof

import FormalEVM.IR.Auto.Chain

/-! Reconstruct the composition of checked operations at the level of
Option. The probe does not unfold solver bodies or branch on successful
intermediates. trackValue folds the continuations into a single equation
for the caller, preserving rejection at any earlier step. -/
namespace FormalEVM.IR.Auto.FrameProof
open Checked
set_option maxHeartbeats 1600000

def Track {α : Type} (r : Option Nat) (x : Option α) (k : α → Prop) :=
  (x = none → r = none) ∧ ∀ a, x = some a → k a

variable {b : Nat} {t : Chain} {xs : List Nat} {r : Option Nat}

theorem closeTrack {s : Option (List Nat)} (ok : Track r s (fun ys => ∃ v, ys = [v] ∧ r = some v)) :
    s = (do let v ← r; return [v]) := by
  cases s with
  | none => rw [ok.1 rfl]; rfl
  | some ys => obtain ⟨_,rfl,hr⟩ := ok.2 ys rfl; rw [hr]; rfl

def Chain.replay (result : Option Nat) : Chain → List Nat → Nat → Prop
  | .go n dest ops tail, xs, budget =>
    xs.length = n ∧ n ≤ 21 ∧ 25 ≤ budget ∧
    Track result (Ops.run ops xs) fun ys =>
      ∃ zs, ys = dest::zs ∧ zs.length ≤ 21 ∧ tail.replay result zs budget
  | .call k back tail, xs, budget =>
    let args := xs.take k.arity
    let ctx := xs.drop (k.arity+1)
    xs = args ++ back::ctx ∧ args.length = k.arity ∧
    ctx.length + 1 + k.reserve ≤ budget ∧ k.accepts args ∧
    Track result (k.apply args) fun v => tail.replay result (v::ctx) budget
  | .exit n ops, xs, budget =>
    xs.length = n ∧ n ≤ 21 ∧ 25 ≤ budget ∧
    Track result (Ops.run ops xs) fun ys => ∃ v, ys = [v] ∧ result = some v

theorem Chain.agrees (h : t.replay r xs b) : t.eval r xs b := by
  induction t generalizing xs with
  | exit => exact ⟨h.1,h.2.1,h.2.2.1,closeTrack h.2.2.2⟩
  | go n dest ops tail ih =>
    obtain ⟨len,bound,space,failed,resume⟩ := h
    refine ⟨len,bound,space,failed,fun ys he _ => ?_⟩
    obtain ⟨zs,eq,lim,next⟩ := resume ys he
    exact ⟨zs,eq,lim,ih next⟩
  | call k back tail ih =>
    obtain ⟨len,bound,space,allowed,failed,resume⟩ := h
    exact ⟨len,bound,space,allowed,failed,fun y he _ => ih (resume y he)⟩

variable {α β : Type}
theorem trackSome (x : α) (p : α → Prop) : Track r (some x) p ↔ p x := by simp [Track]
theorem trackBind (x : Option α) (f : α → Option β) (p : β → Prop) :
    Track r (x.bind f) p ↔ Track r x (fun y => Track r (f y) p) := by
  cases x <;> simp [Track]
theorem trackValue {α : Type} (r : Option Nat) (x : Option α) (f : α → Option Nat) :
    Track r x (fun a => r = f a) ↔ r = x.bind f := by
  cases x <;> simp [Track,eq_comm]

macro "replay_chain" "[" rules:ident,* "]" : tactic => `(tactic|
  (apply Chain.agrees
   simp (config := { maxSteps := 500000 }) [Chain.replay,Ops.run,Op.run,trackBind,trackSome,
     DSL.Checked.Bin.eval,Plain.word,$[$rules:ident],*]
   simp only [trackValue]))

end FormalEVM.IR.Auto.FrameProof


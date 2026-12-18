import FormalEVM.World.TailCheck

/-! Validate cyclic control flow by checking each back edge against a
    separately certified loop header. Abstract stack facts are forgotten
    there. The fuel bounds the acyclic path between headers, never the
    number of iterations of an EVM execution. -/
namespace FormalEVM.EVM.TailCheck

def cyclic (code : Bytes) (size cut : Nat) : Nat → Nat → Stack → Bool
  | 0, _, _ => false
  | fuel+1, pc, xs => accepts code size pc xs
      (fun target ys => target == cut || cyclic code size cut fuel target ys)

end FormalEVM.EVM.TailCheck

namespace FormalEVM.World.Execution.Tail
open Calls EVM.TailCheck

private theorem runCyclic (j : State) (bs : Bytes) {p : Process} {size cut fuel n : Nat} {xs : Stack}
    (body : cyclic (image p) size cut n p.cpu.pc xs = true)
    (cycle : cyclic (image p) size cut fuel cut [] = true)
    (full : size ≤ p.env.data.length) (fit : Fits xs p.cpu.stack) :
    eval j p = eval j (append p bs) := by
  induction gas : p.env.gas using Nat.strongRecOn generalizing p n xs with
  | ind gas ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [cyclic] at body
      obtain ⟨len,copy,bound⟩ := safeBranch (f := p.cpu) body fit
      have result := progress body fit
      have cont (q : Process) (same : image q = image p) (less : q.env.gas < p.env.gas)
          (ready : Ready p (fun target ys => target == cut || cyclic (image p) size cut n target ys) q) :
          eval j q = eval j (append q bs) := by
        obtain ⟨input,ys,pass,fits⟩ := ready
        rw [← same] at pass cycle
        rw [gas] at less
        have enough : size ≤ q.env.data.length := input.symm ▸ full
        rcases Bool.or_eq_true_iff.mp pass with hit | ok
        · have pc : q.cpu.pc = cut := eq_of_beq hit
          have reset : cyclic (image q) size cut fuel q.cpu.pc [] = true := by rw [pc]; exact cycle
          exact ih _ less reset cycle enough (by simp [Fits]) rfl
        · exact ih _ less ok cycle enough fits rfl
      apply transport j (step_append p bs len copy (fun x ys o s => Nat.le_trans (bound x ys o s) full))
      · intro q move
        rw [move] at result
        exact cont q (next_image move) (next_lt move) result
      · intro t move a ran
        rw [move] at result
        exact cont _ (resume_image move ran) (decrease (entered_step move) (a := a) (metered ran)) (result a)

theorem loop (j : State) (bs : Bytes) {p : Process} {size fuel cut : Nat}
    (body : cyclic (image p) size cut fuel p.cpu.pc [] = true)
    (cycle : cyclic (image p) size cut fuel cut [] = true)
    (full : size ≤ p.env.data.length) :
    eval j p = eval j (append p bs) :=
  runCyclic j bs body cycle full (by simp [Fits])

end FormalEVM.World.Execution.Tail

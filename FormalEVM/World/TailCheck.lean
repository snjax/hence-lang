import FormalEVM.World.Tail
import FormalEVM.EVM.TailCheck

/-! Lift the bytecode checker to the journal-aware machine, including both
pre-entry refusal and return from an arbitrary external implementation. -/
namespace FormalEVM.World.Execution.Tail
open Calls EVM.TailCheck
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

private def Ready (p : Process) (size fuel : Nat) (q : Process) : Prop :=
  q.env.data = p.env.data ∧
  ∃ ys, check (image p) size fuel q.cpu.pc ys = true ∧ Fits ys q.cpu.stack

private def After (p : Process) (size fuel : Nat) : Action → Prop
  | .next q => Ready p size fuel q
  | .enter t => ∀ a, Ready p size fuel (resume t a)
  | .halt .. | .unsupported => True

variable {p : Process} {size fuel : Nat} {xs : Stack}

private theorem advanced {cost guard : Nat} {b : EVM.Frame} {j : State}
    (ok : check (image p) size fuel b.pc xs = true) (fits : Fits xs b.stack) :
    After p size fuel (advance p cost guard b j) := by
  unfold advance
  split
  · trivial
  · exact ⟨rfl,xs,ok,fits⟩

private def callAction : Begin Accounts Observation → Action
  | .exception => .halt .exception 0
  | .refused q => .next q
  | .entered t => .enter t
  | .unsupported => .unsupported

private theorem invoked (m : Message)
    (ok : check (image p) size fuel (p.cpu.pc+1) (none::xs) = true)
    (fit : Fits xs m.rest) :
    After p size fuel (callAction (invoke p m)) := by
  simp only [invoke]
  split
  · trivial
  split
  · trivial
  split
  · exact ⟨rfl,_,ok,fit.unknown _⟩
  · exact fun a => ⟨rfl,_,ok,fit.unknown _⟩

private theorem calls (ok : check (image p) size (fuel+1) p.cpu.pc xs = true)
    (fit : Fits xs p.cpu.stack) :
    After p size fuel (callAction (beginCall p)) := by
  unfold beginCall
  dsimp only
  split
  · trivial
  · trivial
  next msg parsed =>
    change parse ((image p)[p.cpu.pc]?.getD 0) p.cpu.stack = .call msg at parsed
    unfold parse at parsed
    split at parsed <;> try contradiction
    all_goals
      rename_i op st
      have h := other (f := p.cpu) ok (by rw [op]; decide)
      rw [op] at h
      rw [st] at fit
      cases parsed
      first | contradiction | exact invoked _ h (fit.drop 7) | exact invoked _ h (fit.drop 6)

private theorem world (ok : check (image p) size (fuel+1) p.cpu.pc xs = true)
    (fit : Fits xs p.cpu.stack) : After p size fuel (Execution.extra p) := by
  have noCopy := (safe (f := p.cpu) ok fit).2.1
  unfold Execution.extra
  dsimp only
  split <;> first | contradiction | exact True.intro | exact calls ok fit | skip
  all_goals
    have h := other (f := p.cpu) ok (by
      first | (rename_i op st; rw [op]; decide) | (rename_i op; rw [op]; decide))
    first | (rename_i op st; rw [op] at h; rw [st] at fit) | (rename_i op; rw [op] at h)
    try contradiction
    try unfold copy
    try dsimp only
    repeat' first
      | exact True.intro
      | exact advanced (xs := none :: xs) h (fit.unknown _)
      | exact advanced (xs := none :: xs.drop 1) h ((fit.drop 1).unknown _)
      | exact advanced (xs := xs.drop 2) h (fit.drop 2)
      | exact advanced (xs := xs.drop 3) h (fit.drop 3)
      | split

private theorem progress (ok : check (image p) size (fuel+1) p.cpu.pc xs = true)
    (fit : Fits xs p.cpu.stack) : After p size fuel (step p) := by
  unfold step
  split
  · rename_i _ _ _ _ localStep
    obtain ⟨ys,accepted,fits⟩ := EVM.TailCheck.next ok fit localStep
    exact advanced accepted fits
  · split <;> trivial
  · trivial
  · exact world ok fit

theorem checked (j : State) (bs : Bytes)
    (ok : check (image p) size fuel p.cpu.pc xs = true)
    (fit : Fits xs p.cpu.stack) (full : size ≤ p.env.data.length) :
    eval j p = eval j (append p bs) := by
  induction fuel generalizing p xs with
  | zero => simp [check] at ok
  | succ fuel ih =>
    obtain ⟨len,copy,bound⟩ := safe (f := p.cpu) ok fit
    have result := progress ok fit
    have cont (q : Process) (same : image q = image p) (ready : Ready p size fuel q) :
        eval j q = eval j (append q bs) := by
      obtain ⟨input,ys,pass,fits⟩ := ready
      rw [← same] at pass
      exact ih pass fits (input.symm ▸ full)
    apply transport j (step_append p bs len copy (fun x ys o s => Nat.le_trans (bound x ys o s) full))
    · intro q move
      rw [move] at result
      exact cont q (next_image move) result
    · intro t move a ran
      rw [move] at result
      exact cont _ (resume_image move ran) (result a)

end FormalEVM.World.Execution.Tail

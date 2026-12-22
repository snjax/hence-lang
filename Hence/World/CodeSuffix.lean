import Hence.World.CodeProbe
import Hence.World.TailCheck

/-! Probe a dynamic call tree only up to its last child on each path. Check
    the suspended bytecode for both branches of every JUMPI, irrespective of
    exit, gas, memory, storage and return data from the child. -/
namespace Hence.World.Execution.Coverage.Suffix
open EVM.TailCheck Calls
attribute [local irreducible] step run eval
set_option maxRecDepth 12000
set_option maxHeartbeats 900000

/-- Share TailCheck's abstract stack and successors. CALLDATASIZE can be
    treated as unknown here because we only need progress, not ABI invariance.
    A separate branch budget bounds the number of paths explored. -/
def scan (code : Bytes) (size : Nat) : Nat → Nat → Nat → Stack → Bool
  | 0,_,_,_ => false
  | fuel+1,budget,pc,xs =>
    let op := (code[pc]?.getD 0).toNat
    let charge := if op == 0x57 then 1 else 0
    let cont := scan code size fuel (budget-charge)
    localOpcode op && decide (charge ≤ budget) &&
      if op = 0x36 then cont (pc+1) (none::xs)
      else EVM.TailCheck.accepts code size pc xs cont

def last (t : Call) : Bool :=
  scan (image t.suspended) t.suspended.env.data.length 96 5
    t.suspended.cpu.pc (none :: t.suspended.cpu.stack.map some)

private theorem advanceSize {p : Process} {k : Nat → Stack → Bool} {xs : Stack}
    (op : ((image p)[p.cpu.pc]?.getD 0).toNat = 0x36)
    (ok : k (p.cpu.pc+1) (none::xs) = true) (fit : Fits xs p.cpu.stack) :
    Tail.After p k (step p) := by
  have move : EVM.step (image p) (Pure.input p.env) p.cpu =
      .next 2 ⟨p.cpu.pc+1,p.env.data.length :: p.cpu.stack,p.cpu.memory⟩ := by
    unfold EVM.step
    dsimp only
    rw [op]
    rfl
  rw [step_pure move]
  exact Tail.advanced ok (fit.unknown _)

private theorem done {p : Process} {size fuel budget : Nat} {xs : Stack}
    (pass : scan (image p) size fuel budget p.cpu.pc xs = true)
    (fit : Fits xs p.cpu.stack) (j : State) :
    ∃ o, eval j p = some o ∧ o.observed = p.observations := by
  induction fuel generalizing p budget xs with
  | zero => contradiction
  | succ n ih =>
    rw [scan] at pass
    obtain ⟨guarded,pass⟩ := Bool.and_eq_true_iff.mp pass
    have op := (Bool.and_eq_true_iff.mp guarded).1
    let charge := if ((image p)[p.cpu.pc]?.getD 0).toNat == 0x57 then 1 else 0
    have after : Tail.After p (scan (image p) size n (budget-charge)) (step p) := by
      split at pass
      · exact advanceSize ‹_› pass fit
      · exact Tail.progress pass fit
    cases move : step p with
    | next q =>
      rw [move] at after
      obtain ⟨_,ys,success,fit'⟩ := after
      rw [eval_next move]
      rw [← next_image move] at success
      obtain ⟨o,ran,prev⟩ := ih success fit'
      exact ⟨o,ran,prev.trans (historyNext move)⟩
    | halt => exact ⟨_,halt move j,rfl⟩
    | enter t => exact (noEntry op move).elim
    | unsupported =>
      simp only [localOpcode,Bool.and_eq_true] at op
      exact (supported op.1.1.1 move).elim

private theorem knownStack (xs : List Nat) : Fits (xs.map some) xs := by
  intro i x h
  rw [List.getElem?_map] at h
  cases e : xs[i]? <;> simp [e] at h
  exact congrArg some h

theorem quiet : Probe.Quiet last := by
  intro p t a move ok ran j
  unfold last at ok
  rw [← Probe.resume_image_eq move ran] at ok
  exact done (p:=resume t a) ok ((knownStack t.suspended.cpu.stack).unknown _) j

theorem safe : Probe.Safe last := quiet.safe

def checkFrames := Probe.checkFramesWith last

theorem frames {test : Frame → Bool} {n : Nat} {j : State} {f : Frame}
    (ok : checkFrames test n j f = true) :
    ∃ a, run j f = some a ∧ test f = true ∧ a.observed.all (fun b => test b.frame) = true :=
  Probe.framesWith quiet ok

def checks := Probe.checkWith last

theorem total {n : Nat} {j : State} {f : Frame} (ok : checks n j f = true) :
    ∃ a, run j f = some a :=
  Probe.totalWith safe ok

end Hence.World.Execution.Coverage.Suffix

import Hence.World.CodeLocal
import Hence.World.CodeReceipts
import Hence.World.ExecutionOps

/-! A bounded executable check for frames with dynamic targets. Run the
    concrete prefix through the real machine, including completed siblings.
    At the last call we can certify a whole subtree without running it.
    Exhausting the search budget never supplies an EVM outcome. -/
namespace Hence.World.Execution.Coverage.Probe
open Calls
attribute [local irreducible] run eval step
set_option maxHeartbeats 450000

/-- After the child returns, STOP and fallthrough need no information
    about its exit, return bytes, remaining gas or journal. -/
def ends (t : Call) : Bool :=
  (image t.suspended)[t.suspended.cpu.pc]?.getD 0 == 0

/-- The policy certifies the suspended continuation independently of
    the child's response. Other calls replay the child before continuing. -/
def Safe (last : Call → Bool) : Prop :=
  ∀ {p t a}, step p = .enter t → last t = true → run t.entry t.child = some a →
    ∀ entry, ∃ out, eval entry (resume t a) = some out

def inspectWith (last : Call → Bool) : Nat → Process → Bool
  | 0, _ => false
  | n+1, p =>
    match step p with
    | .unsupported => false
    | .halt .. => true
    | .next q => inspectWith last n q
    | .enter t =>
      if precompile t.child.codeAt then false
      else if last t then
        localOnly (t.entry.ledger.code t.child.codeAt) || inspectWith last n (start t.entry t.child)
      else
        match drive t.entry n (start t.entry t.child) with
        | some a => inspectWith last n (resume t a)
        | none => false

def checkWith (last : Call → Bool) (fuel : Nat) (j : State) (f : Frame) : Bool :=
  !precompile f.codeAt && (localOnly (j.ledger.code f.codeAt) || inspectWith last fuel (start j f))

def inspect := inspectWith ends
def checks := checkWith ends

variable {p : Process} {t : Call} {j : State} {f : Frame} {a : Outcome} {n : Nat}

theorem resume_image_eq (move : step p = .enter t) (ran : run t.entry t.child = some a) :
    image (resume t a) = image t.suspended := by
  have e := entered (entered_step move)
  unfold image
  rw [resume_code move ran, e.touch]
  rfl

private theorem stopped : Safe ends := by
  intro p t a move last ran entry
  have endOp : Execution.opcode (resume t a) = 0 := by
    unfold Execution.opcode
    rw [resume_image_eq move ran]
    change ((image t.suspended)[t.suspended.cpu.pc]?.getD 0).toNat = 0
    rw [beq_iff_eq.mp last]; rfl
  have pure : EVM.step (image (resume t a)) (Pure.input (resume t a).env) (resume t a).cpu =
      .halt 0 false [] := by
    unfold Execution.opcode at endOp
    unfold EVM.step
    dsimp only
    rw [endOp]
    rfl
  exact ⟨_, halt (halt_pure pure (Nat.zero_le _)) entry⟩

theorem completed (native : precompile f.codeAt = false)
    (done : drive j n (start j f) = some a) : run j f = some a := by
  have more := drive_more done (Nat.le_max_left n (f.gas+1))
  rw [drive_eval j _ (show (start j f).env.gas < max n (f.gas+1) from
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _))] at more
  exact run_of_path native (Path.refl _) more

/-- A bounded run already visited every prefix needed by the checker.
    Reuse this evidence when the next request needs the resulting state. -/
theorem inspectedWith (last : Call → Bool) (done : drive j n p = some a) :
    inspectWith last n p = true := by
  induction n generalizing p j a with
  | zero => contradiction
  | succ n ih =>
    rw [drive] at done
    rw [inspectWith]
    cases move : step p <;> rw [move] at done
    case unsupported => contradiction
    case next => exact ih done
    case enter t =>
      dsimp only at done ⊢
      split at done
      · contradiction
      next ordinary =>
        rw [ite_eq_right ordinary]
        cases child : drive t.entry n (start t.entry t.child) with
        | none => rw [child] at done; contradiction
        | some o =>
          rw [child] at done
          split
          · exact Bool.or_eq_true_iff.mpr (.inr (ih child))
          · exact ih done

theorem inspected (done : drive j n p = some a) : inspect n p = true :=
  inspectedWith ends done

theorem of_drive (native : precompile f.codeAt = false)
    (done : drive j n (start j f) = some a) : checks n j f = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by simp [native],Bool.or_eq_true_iff.mpr (.inr (inspected done))⟩

theorem soundWith {last : Call → Bool} (safe : Safe last) (ok : inspectWith last n p = true)
    (entry : State) : ∃ a, eval entry p = some a := by
  induction n generalizing p entry with
  | zero => contradiction
  | succ n ih =>
    rw [inspectWith] at ok
    cases move : step p <;> rw [move] at ok
    case unsupported => contradiction
    case halt => exact ⟨_,halt move entry⟩
    case next => rw [eval_next move]; exact ih ok _
    case enter t =>
      dsimp only at ok
      split at ok
      · contradiction
      next ordinary =>
        have native := Bool.eq_false_iff.mpr ordinary
        rw [eval_enter (entered_step move)]
        split at ok
        next tail =>
          have child : ∃ a, run t.entry t.child = some a := by
            rcases Bool.or_eq_true_iff.mp ok with leaf | nested
            · exact local_total leaf rfl native
            · obtain ⟨a,ran⟩ := ih nested t.entry
              exact ⟨a,run_of_path native (Path.refl _) ran⟩
          obtain ⟨a,ran⟩ := child
          rw [ran, Option.bind_some]
          exact safe move tail ran entry
        next =>
          split at ok
          next a done =>
            rw [completed native done, Option.bind_some]
            exact ih ok _
          next => contradiction

theorem sound (ok : inspect n p = true) (entry : State) : ∃ a, eval entry p = some a :=
  soundWith stopped ok entry

theorem totalWith {last : Call → Bool} (safe : Safe last) (ok : checkWith last n j f = true) :
    ∃ a, run j f = some a := by
  obtain ⟨outside,valid⟩ := Bool.and_eq_true_iff.mp ok
  have native : precompile f.codeAt = false := by simpa using outside
  rcases Bool.or_eq_true_iff.mp valid with leaf | prefixOk
  · exact local_total leaf rfl native
  obtain ⟨a,ran⟩ := soundWith safe prefixOk j
  exact ⟨a,run_of_path native (Path.refl _) ran⟩

theorem total (ok : checks n j f = true) : ∃ a, run j f = some a :=
  totalWith stopped ok

theorem children (ok : checks n j f = true) : Children j f := by
  obtain ⟨a,ran⟩ := total ok
  exact (Receipts.of_spec (post := fun _ => True) ⟨a,ran,trivial⟩).children

end Hence.World.Execution.Coverage.Probe

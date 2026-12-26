import Hence.World.Metered

/-! Running a supported frame with any larger recursion bound gives the
    same result. An unsupported child cannot become supported merely by
    entering it through a parent with more gas. -/
namespace Hence.World.Execution
open Calls
set_option maxHeartbeats 1100000
set_option maxRecDepth 10000

variable [H : EVM.Hash]

private def Positive : EVM.Action → Prop
  | .next n _ => 0 < n
  | _ => True

omit H in
private theorem positive (code : Bytes) (i : EVM.Input) (b : EVM.Frame) :
    Positive (EVM.step code i b) := by
  unfold EVM.step
  dsimp only
  split <;> first | exact True.intro | apply Nat.zero_lt_succ | skip
  all_goals repeat' first | exact (EVM.further_some (by assumption)).1 | split | exact True.intro |
    apply Nat.zero_lt_succ | (change 0 < _; omega)

private def Charged : EVM.Storage.Action → Prop
  | .next n _ _ _ => 0 < n
  | _ => True

private theorem charged (code : Bytes) (i : EVM.Input) (e : EVM.Storage.Env)
    (b : EVM.Frame) (s : EVM.Storage.State) :
    Charged (EVM.Storage.step code i e b s) := by
  have pos := positive code i b
  unfold EVM.Storage.step
  cases h : EVM.step code i b <;> rw [h] at pos <;> try exact True.intro
  · exact pos
  change Charged (EVM.Storage.extra _ _ _ _)
  unfold EVM.Storage.extra
  dsimp only
  split <;> first | exact True.intro | apply Nat.zero_lt_succ | skip
  all_goals repeat' first | split | exact True.intro | apply Nat.zero_lt_succ |
    (change 0 < _; simp only [EVM.Storage.sloadCost,EVM.Storage.sstoreCost]; repeat' first | split | decide) |
    (change 0 < _; omega)

private def Strict (p : Process) : Action → Prop
  | .next q => q.env.gas < p.env.gas
  | .enter t => beginCall p = .entered t
  | _ => True

omit H in
private theorem strict_advance (p : Process) (cost guard : Nat) (b : EVM.Frame) (j : State)
    (pos : 0 < cost) : Strict p (advance p cost guard b j) := by
  unfold advance
  split
  · trivial
  · change p.env.gas - cost < p.env.gas
    omega

omit H in
private theorem strict_copy (p : Process) (bs dst off size rest) {mem : Bool} :
    Strict p (copy p bs dst off size rest mem) := by
  unfold copy
  dsimp only
  split
  · trivial
  · exact strict_advance _ _ _ _ _ (by omega)

omit H in
private theorem strict_answer {p : Process} {t : Call} {a : Outcome} (h : beginCall p = .answered t a) :
    Strict p (.next (finishCall t a)) := by
  have it := answered h
  have facts := dialled it.dials
  have afford := facts.affordable
  have left := it.gas
  rw [frame_gas facts.dispatch] at left
  change t.suspended.env.gas + a.gasLeft < p.env.gas
  rw [facts.reserved]
  have fee : stipend t.msg < overhead p t.msg := by
    unfold stipend overhead
    dsimp only
    split <;> split <;> omega
  unfold forwarded at left ⊢
  omega

omit H in
private theorem strict_refusal {p q : Process} (h : beginCall p = .refused q) :
    Strict p (.next q) := by
  replace h := begin_refused h
  unfold dial at h
  dsimp only at h
  split at h <;> try contradiction
  next msg _ =>
    simp only [invoke] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases h
    change p.env.gas - overhead p msg - forwarded _ msg.requested +
      (forwarded _ msg.requested + stipend msg) < _
    have fee : stipend msg < overhead p msg := by
      unfold stipend overhead
      dsimp only
      split <;> split <;> omega
    unfold forwarded
    omega

omit H in
private theorem strict_extra (p : Process) : Strict p (extra p) := by
  unfold extra
  dsimp only
  split <;> first
    | exact strict_advance _ _ _ _ _ (by decide)
    | exact strict_advance _ _ _ _ _ (by split <;> decide)
    | exact strict_copy ..
    | exact True.intro
    | skip
  all_goals split <;> first
    | exact strict_advance _ _ _ _ _ (by decide)
    | exact strict_copy ..
    | exact True.intro
    | exact (by assumption : beginCall p = .entered _)
    | exact strict_refusal (by assumption)
    | exact strict_answer (by assumption)

private theorem strict (p : Process) : Strict p (step p) := by
  have h := charged (image p) (Pure.input p.env) (context p.journal p.env) p.cpu
    (project p.journal p.env.owner)
  unfold step
  split
  · rename_i eq
    rw [eq] at h
    exact strict_advance _ _ _ _ _ h
  · split <;> exact True.intro
  · exact True.intro
  · exact strict_extra _

theorem next_lt {p q : Process} (move : step p = .next q) : q.env.gas < p.env.gas := by
  have h := strict p
  rw [move] at h
  exact h

theorem drive_eq {n m : Nat} (j : State) (p : Process)
    (a : p.env.gas < n) (b : p.env.gas < m) : drive j n p = drive j m p := by
  induction n generalizing m j p with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have bound := strict p
      rw [drive,drive]
      cases h : step p <;> rw [h] at bound <;> dsimp only [Strict] at bound ⊢
      case next q => exact ih j q (by omega) (by omega)
      case enter t =>
        split
        · rfl
        have cost := child_gas bound
        have child := ih (m:=m) t.entry (start t.entry t.child)
          (show t.child.gas < n by omega) (show t.child.gas < m by omega)
        rw [child]
        cases hr : drive t.entry m (start t.entry t.child) with
        | none => rfl
        | some out =>
          have paid : out.gasLeft ≤ t.child.gas := drive_metered hr
          have less : (resume t out).env.gas < p.env.gas := decrease bound (a:=out) paid
          exact ih j (resume t out) (by omega) (by omega)

theorem drive_eval {n : Nat} (j : State) (p : Process)
    (a : p.env.gas < n) : drive j n p = eval j p :=
  drive_eq _ _ a (Nat.lt_succ_self _)

theorem eval_next {p q : Process} (move : step p = .next q) (j : State) :
    eval j p = eval j q := by
  rw [eval,drive,move]
  exact drive_eval _ _ (next_lt move)

theorem eval_enter {p : Process} {t : Call}
    (entered : beginCall p = .entered t) (j : State) :
    eval j p = (run t.entry t.child).bind (fun a => eval j (resume t a)) := by
  rw [eval,drive,step_enter entered,run]
  dsimp only
  split
  · rfl
  rw [drive_eq t.entry (start t.entry t.child)
    (show (start t.entry t.child).env.gas < p.env.gas from child_gas entered)
    (show (start t.entry t.child).env.gas < t.child.gas+1 from Nat.lt_succ_self _)]
  cases h : drive t.entry (t.child.gas+1) (start t.entry t.child) with
  | none => rfl
  | some a =>
    have paid : a.gasLeft ≤ t.child.gas := drive_metered h
    exact drive_eval _ _ (decrease entered (a:=a) paid)

end Hence.World.Execution

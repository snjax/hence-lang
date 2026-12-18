import FormalEVM.EVM.Tail
import FormalEVM.World.ExecutionHistory
import FormalEVM.World.ExecutionOps
import FormalEVM.World.Fuel

/-! Lockstep transport of one execution when the caller supplies extra bytes.
Child frames receive their exact original calldata, gas and journal. Only the
suspended parent keeps the extra bytes. -/
namespace FormalEVM.World.Execution.Tail
open Calls
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

def append (p : Process) (bs : Bytes) : Process :=
  {p with env := {p.env with data := p.env.data ++ bs}}

def pause (t : Call) (bs : Bytes) : Call :=
  {t with suspended := append t.suspended bs}

def extend (bs : Bytes) : Action → Action
  | .next q => .next (append q bs)
  | .enter t => .enter (pause t bs)
  | .halt e g => .halt e g
  | .unsupported => .unsupported

private def extendCall (bs : Bytes) : Begin Accounts Observation → Begin Accounts Observation
  | .refused q => .refused (append q bs)
  | .entered t => .entered (pause t bs)
  | .exception => .exception
  | .unsupported => .unsupported

private theorem invoke_append (p : Process) (m : Message) (bs : Bytes) :
    invoke (append p bs) m = extendCall bs (invoke p m) := by
  have price : overhead (append p bs) m = overhead p m := rfl
  have child (args : Bytes) (gas : Nat) :
      (append p bs).env.child m.kind m.target args gas =
      p.env.child m.kind m.target args gas := by cases m.kind <;> rfl
  unfold invoke
  simp only [price,show (append p bs).env.gas = p.env.gas from rfl,
    show (append p bs).cpu = p.cpu from rfl, child]
  split
  · rfl
  split
  · rfl
  dsimp only [append]
  split <;> first | rfl | (rename_i h; simp only [h, ↓reduceIte]; rfl)

private theorem call_append (p : Process) (bs : Bytes) :
    beginCall (append p bs) = extendCall bs (beginCall p) := by
  unfold beginCall
  dsimp only
  rw [show (append p bs).journal = p.journal from rfl,
    show (append p bs).env.codeAt = p.env.codeAt from rfl,
    show (append p bs).cpu = p.cpu from rfl]
  split <;> first | rfl | exact invoke_append ..

private theorem advance_append (p : Process) (bs : Bytes) (cost guard : Nat)
    (b : EVM.Frame) (j : State) :
    advance (append p bs) cost guard b j = extend bs (advance p cost guard b j) := by
  unfold advance
  dsimp only [append]
  split <;> first | rfl | (rename_i h; simp only [h, ↓reduceIte]; rfl)

private theorem copy_append (p : Process) (bs data : Bytes) (a b n : Nat) (s : List Nat) :
    copy (append p bs) data a b n s = extend bs (copy p data a b n s) := by
  unfold copy
  simp only [show (append p bs).cpu = p.cpu from rfl,
    show (append p bs).env.gas = p.env.gas from rfl, advance_append]
  split <;> first | rfl | (rename_i h; simp only [h, ↓reduceIte]; rfl)

private theorem extra_append (p : Process) (bs : Bytes) (noCopy : opcode p ≠ 0x37) :
    extra (append p bs) = extend bs (extra p) := by
  unfold extra
  unfold opcode at noCopy
  simp only [show image (append p bs) = image p from rfl,
    show (append p bs).cpu = p.cpu from rfl, call_append, advance_append, copy_append]
  split <;> first | rfl | contradiction | skip
  all_goals
    try simp only [show (append p bs).env.readOnly = p.env.readOnly from rfl,
      show (append p bs).returnData = p.returnData from rfl]
    first | (cases beginCall p <;> rfl) | (split <;> rfl)

theorem step_append (p : Process) (bs : Bytes) (noLength : opcode p ≠ 0x36)
    (noCopy : opcode p ≠ 0x37)
    (bounded : ∀ x xs, opcode p = 0x35 → p.cpu.stack = x::xs → x+32 ≤ p.env.data.length) :
    step (append p bs) = extend bs (step p) := by
  have same : EVM.Storage.step (image (append p bs)) (Pure.input (append p bs).env)
      (context (append p bs).journal (append p bs).env) (append p bs).cpu
      (project (append p bs).journal (append p bs).env.owner) = _ :=
    EVM.Storage.step_append (image p) (Pure.input p.env) (context p.journal p.env)
      p.cpu (project p.journal p.env.owner) bs noLength bounded
  unfold step
  rw [same]
  split
  · exact advance_append ..
  · rw [show (append p bs).env.gas = p.env.gas from rfl]
    split <;> rfl
  · rfl
  · exact extra_append p bs noCopy

private theorem bind_eq {α β : Type} (x : Option α) (f g : α → Option β)
    (same : ∀ a, x = some a → f a = g a) : x.bind f = x.bind g := by
  cases x with
  | none => rfl
  | some a => exact same a rfl

theorem transport {p : Process} {bs : Bytes} (j : State)
    (same : step (append p bs) = extend bs (step p))
    (localStep : ∀ q, step p = .next q → eval j q = eval j (append q bs))
    (child : ∀ t, step p = .enter t → ∀ a, run t.entry t.child = some a →
      eval j (resume t a) = eval j (append (resume t a) bs)) :
    eval j p = eval j (append p bs) := by
  cases h : step p with
  | next q => rw [h,extend] at same; rw [eval_next h,eval_next same,localStep q h]
  | enter t =>
    rw [h,extend] at same
    rw [eval_enter (entered_step h),eval_enter (entered_step same)]
    exact bind_eq (run t.entry t.child) (fun a => eval j (resume t a))
      (fun a => eval j (append (resume t a) bs)) (child t h)
  | halt e g => rw [h,extend] at same; rw [halt h,halt same]; rfl
  | unsupported =>
    rw [h,extend] at same
    unfold eval
    rw [drive,drive,h,same]

end FormalEVM.World.Execution.Tail

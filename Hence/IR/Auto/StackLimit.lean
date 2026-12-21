import Hence.World.CodeProgress

/-! Every prefix of an EVM frame respects the stack bound. A refused CALL,
    STATICCALL or DELEGATECALL leaves room for a branch on the result even
    when the incoming stack was full. This also covers resumes after an
    arbitrary number of child calls. -/
namespace Hence.IR.Auto.StackLimit
open World World.Execution World.Calls

private theorem decoded {op : UInt8} {xs : List Nat} {m : Message}
    (h : parse op xs = .call m) (room : xs.length ≤ 1024) :
    (op.toNat = 0xf1 ∨ op.toNat = 0xf4 ∨ op.toNat = 0xfa) ∧ m.rest.length ≤ 1018 := by
  unfold parse at h
  split at h <;> try contradiction
  all_goals
    cases h
    constructor
    · simp_all
    simp only [List.length_cons] at *
    omega

private def Fits : Action → Prop
  | .next q => q.cpu.stack.length ≤ 1024
  | .enter t => ∀ a, (resume t a).cpu.stack.length ≤ 1024
  | _ => True

private theorem advance_ok (p fee guard cpu j) : Fits (advance p fee guard cpu j) := by
  unfold advance
  split
  · trivial
  change cpu.stack.length ≤ 1024
  omega

private theorem copy_ok (p bs dst off size rest) {mem : Bool} : Fits (copy p bs dst off size rest mem) := by
  unfold copy
  dsimp only
  split
  · trivial
  exact advance_ok ..

private def callAction : Begin Accounts Observation → Action
  | .exception => .halt .exception 0
  | .refused q => .next q
  | .entered t => .enter t
  | .unsupported => .unsupported

private theorem call_ok (p : Process) (room : p.cpu.stack.length ≤ 1024) :
    Fits (callAction (beginCall p)) := by
  unfold beginCall
  dsimp only
  split <;> try exact True.intro
  next msg parsed =>
    have bound := (decoded parsed room).2
    simp only [invoke]
    split <;> try exact True.intro
    split <;> try exact True.intro
    split
    · change (0 :: msg.rest).length ≤ 1024
      simp only [List.length_cons]; omega
    intro a
    change ((if a.exit.success then 1 else 0) :: msg.rest).length ≤ 1024
    simp only [List.length_cons]; omega

private theorem step_ok (p : Process) (room : p.cpu.stack.length ≤ 1024) : Fits (step p) := by
  unfold step
  split
  · exact advance_ok ..
  · split <;> trivial
  · trivial
  unfold extra
  dsimp only
  split <;> first | exact advance_ok .. | exact copy_ok .. | exact True.intro | exact call_ok p room | skip
  all_goals split <;> first | exact advance_ok .. | exact copy_ok .. | exact True.intro

variable {p q : Process} {j : State} {f : Frame}

theorem reached (path : Coverage.Reached (start j f) p) : p.cpu.stack.length ≤ 1024 := by
  induction path with
  | start => exact Nat.zero_le _
  | next _ move ih =>
    have ok := step_ok _ ih
    rw [move] at ok
    exact ok
  | returned _ move _ ih =>
    have ok := step_ok _ ih
    rw [move] at ok
    exact ok _

theorem returned {t : Call} (path : Coverage.Reached (start j f) p)
    (move : step p = .enter t) (a : Outcome) :
    let op := ((image p)[p.cpu.pc]?.getD 0).toNat
    (op = 0xf1 ∨ op = 0xf4 ∨ op = 0xfa) ∧ (resume t a).cpu.pc = p.cpu.pc+1 ∧
      (resume t a).cpu.stack = (if a.exit.success then 1 else 0)::t.msg.rest ∧
      t.msg.rest.length ≤ 1018 := by
  have raw := entered_step move
  obtain ⟨tag,bound⟩ := decoded (entered raw).opcode (reached path)
  refine ⟨tag,?_,?_,bound⟩
  all_goals
    unfold beginCall at raw
    dsimp only at raw
    split at raw <;> try contradiction
    simp only [invoke] at raw
    split at raw <;> try contradiction
    split at raw <;> try contradiction
    split at raw <;> try contradiction
    cases raw
    rfl

theorem refused (path : Coverage.Reached (start j f) p) (h : beginCall p = .refused q) :
    let op := ((image p)[p.cpu.pc]?.getD 0).toNat
    (op = 0xf1 ∨ op = 0xf4 ∨ op = 0xfa) ∧ step p = .next q ∧ q.cpu.pc = p.cpu.pc+1 ∧
      q.returnData = [] ∧ ∃ xs, q.cpu.stack = 0::xs ∧ xs.length ≤ 1018 := by
  have raw := h
  unfold beginCall at raw
  dsimp only at raw ⊢
  split at raw <;> try contradiction
  next msg parsed =>
    obtain ⟨tag,bound⟩ := decoded parsed (reached path)
    refine ⟨tag,?_,?_⟩
    · change ((image p)[p.cpu.pc]?.getD 0).toNat = 0xf1 ∨
        ((image p)[p.cpu.pc]?.getD 0).toNat = 0xf4 ∨
        ((image p)[p.cpu.pc]?.getD 0).toNat = 0xfa at tag
      rcases tag with tag | tag | tag <;>
        (rw [step,EVM.Storage.step,EVM.step]
         dsimp only
         rw [tag]
         change extra p = .next q
         rw [extra]
         dsimp only
         rw [tag,h] <;> rfl)
    simp only [invoke] at raw
    split at raw <;> try contradiction
    split at raw <;> try contradiction
    split at raw <;> try contradiction
    cases raw
    exact ⟨rfl,rfl,msg.rest,rfl,bound⟩

end Hence.IR.Auto.StackLimit

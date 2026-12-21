import Hence.World.CodeProbe
import Hence.World.CodeImages
import Hence.IR.Auto.InstructionScan

/-! Full-frame support from the actual execution tree or static image checks.
    Nested execution includes earlier completed calls. The reporter never
    treats a missing rule as an EVM failure or fabricates a child receipt. -/
namespace Hence.IR.Auto.FrameSupport
open World World.Execution

/-- Retain the actual entry and, for an unsupported instruction, all
    machine inputs to that step. A precompile has no first instruction. -/
structure Gap where
  entry : State
  frame : Frame
  before : Option Process

def Gap.reached (issue : Gap) (j : State) (f : Frame) :=
  Coverage.Descendant j f issue.entry issue.frame ∧
  match issue.before with
  | none => Calls.precompile issue.frame.codeAt = true
  | some p => Calls.precompile issue.frame.codeAt = false ∧
      Coverage.Reached (start issue.entry issue.frame) p ∧ step p = .unsupported

inductive Report where
  | completed (out : Outcome)
  | missing (issue : Gap)
  | exhausted

private def walk (entry : State) (frame : Frame) : Nat → Process → Report
  | 0,_ => .exhausted
  | fuel+1,p =>
    match step p with
    | .unsupported => .missing ⟨entry,frame,some p⟩
    | .halt e gas => .completed (close entry p e gas)
    | .next q => walk entry frame fuel q
    | .enter t =>
      if Calls.precompile t.child.codeAt then .missing ⟨t.entry,t.child,none⟩
      else match walk t.entry t.child fuel (start t.entry t.child) with
        | .completed a => walk entry frame fuel (resume t a)
        | .missing issue => .missing issue
        | .exhausted => .exhausted

def inspect (j : State) (f : Frame) : Report :=
  if Calls.precompile f.codeAt then .missing ⟨j,f,none⟩
  else walk j f (f.gas+1) (start j f)

def Report.valid (expected : Option Outcome) (j : State) (f : Frame) : Report → Prop
  | .completed a => expected = some a
  | .missing x => expected = none ∧ x.reached j f
  | .exhausted => False

variable {j k : State} {f g : Frame} {p : Process}
attribute [local irreducible] run step

private theorem walk_ok {fuel : Nat} (node : Coverage.Descendant j f k g)
    (ordinary : Calls.precompile g.codeAt = false) (path : Coverage.Reached (start k g) p)
    (gas : p.env.gas < fuel) : (walk k g fuel p).valid (eval k p) j f := by
  induction fuel generalizing k g p with
  | zero => omega
  | succ n ih =>
    rw [walk]
    have below := fun {a : Nat} (lt : a < p.env.gas) => Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ gas)
    cases move : step p
    case halt => exact halt move k
    case unsupported =>
      exact ⟨by rw [eval,drive,move],node,ordinary,path,move⟩
    case next =>
      rw [eval_next move]
      exact ih node ordinary (path.next move) (below (next_lt move))
    case enter t =>
      have raw := entered_step move
      have child := node.enter path move
      rw [eval_enter raw]
      dsimp only
      split
      next native => exact ⟨by rw [run,ite_eq_left native]; rfl,child,native⟩
      next notNative =>
        have normal := Bool.eq_false_iff.mpr notNative
        have ok := ih child normal .start (below (child_gas raw))
        have eq : run t.entry t.child = eval t.entry (start t.entry t.child) := by
          rw [run,ite_eq_right notNative]
          rfl
        cases result : walk t.entry t.child n (start t.entry t.child) <;> rw [result] at ok
        case exhausted => exact ok
        case missing issue => exact ⟨by rw [eq,ok.1]; rfl,ok.2⟩
        case completed a =>
          have ran : run t.entry t.child = some a := eq.trans ok
          rw [ran, Option.bind_some]
          exact ih node ordinary (path.returned move ran) (below (Calls.decrease raw (a:=a) (metered ran)))

/-- At canonical fuel, the reporter gives exactly the machine outcome or
    the actual missing case. Exhaustion cannot explain a missing outcome. -/
theorem precise (j : State) (f : Frame) : (inspect j f).valid (run j f) j f := by
  unfold inspect
  rw [run]
  split
  next native => exact ⟨rfl,.root,native⟩
  next ordinary => exact walk_ok .root (Bool.eq_false_iff.mpr ordinary) .start (Nat.lt_succ_self _)

theorem Gap.blocks {x : Gap} (site : x.reached j f) : run j f = none := by
  cases done : run j f with
  | none => rfl
  | some a =>
    obtain ⟨out,ran⟩ := site.1.receipt done
    have why := site.2
    cases e : x.before <;> rw [e] at why
    case none => rw [run,ite_eq_left why] at ran; contradiction
    case some q =>
      have frame : eval x.entry (start x.entry x.frame) = some out := by
        rw [run,ite_eq_right (Bool.eq_false_iff.mp why.1)] at ran
        exact ran
      rw [why.2.1.eval_eq,eval,drive,why.2.2] at frame
      contradiction

theorem missing_iff : run j f = none ↔ ∃ x, Gap.reached x j f := by
  refine ⟨fun absent => ?_, fun ⟨_,site⟩ => Gap.blocks site⟩
  have ok := precise j f
  rw [absent] at ok
  cases found : inspect j f <;> rw [found] at ok <;> simp only [Report.valid] at ok
  · contradiction
  · exact ⟨_,ok.2⟩

def accepts (code : Bytes) := InstructionScan.blocks (fun _ => Coverage.opcode) code
def localOnly (code : Bytes) := InstructionScan.blocks (fun _ => Coverage.localOpcode) code

variable {code body : Bytes}

private theorem supported (h : Coverage.opcode (opcode p) = true) :
    step p ≠ .unsupported := by
  intro bad
  unfold step at bad
  split at bad
  · unfold advance at bad; split at bad <;> contradiction
  · split at bad <;> contradiction
  · contradiction
  · rename_i failed
    rcases Bool.or_eq_true_iff.mp h with localOp | extraOp
    · exact EVM.supported_step localOp failed
    · exact supported_extra extraOp bad

private theorem strict (cert : Coverage.accepts code = true)
    (installed : k.ledger.code g.codeAt = code) (path : Coverage.Reached (start k g) p) :
    step p ≠ .unsupported := by
  apply supported
  unfold opcode
  rw [path.same.trans installed]
  exact Coverage.current (path.covered (allowed:=Coverage.opcode) cert installed) rfl

/-- A missing case cannot be located in the certified image. This applies
    to callbacks and DELEGATECALL that select the same code address. -/
theorem external {x : Gap} (cert : Coverage.accepts body = true)
    (installed : j.ledger.code f.codeAt = body) (ordinary : Calls.precompile f.codeAt = false)
    (missing : x.reached j f) : x.frame.codeAt ≠ f.codeAt := by
  intro same
  have why := missing.2
  cases e : x.before <;> rw [e] at why
  · exact Bool.noConfusion (why.symm.trans (same ▸ ordinary))
  · exact strict cert (by rw [missing.1.images,same,installed]) why.2.1 why.2.2

/-- Check the deployed image at any owner. No source state, child
    receipt, address catalog or lower bound on gas is required. -/
def Covers (body : Bytes) : Prop :=
  ∀ (j : State) (f : Frame), j.ledger.code f.codeAt = body → Calls.precompile f.codeAt = false →
    match inspect j f with
    | .completed a => run j f = some a ∧ Coverage.Children j f
    | .missing x => run j f = none ∧ ¬ Coverage.Children j f ∧
        x.reached j f ∧ x.frame.codeAt ≠ f.codeAt
    | .exhausted => False

theorem covers (cert : Coverage.accepts body = true) : Covers body := by
  intro j f installed ordinary
  have ok := precise j f
  cases result : inspect j f <;> rw [result] at ok
  case exhausted => exact ok
  case completed a =>
    exact ⟨ok,(Coverage.Receipts.of_spec (post:=fun _ => True) ⟨a,ok,trivial⟩).children⟩
  case missing x =>
    refine ⟨ok.1,?_,ok.2,external cert installed ordinary ok.2⟩
    intro children
    obtain ⟨a,ran⟩ := Coverage.run_total cert installed ordinary children
    rw [ok.1] at ran
    contradiction

/-- A table with compatible blocks can discharge the child premise even
    when metadata or inline data contains unsupported instructions. -/
theorem images {table : List Bytes} (cert : Coverage.accepts body = true)
    (checked : table.all accepts = true) (live : Coverage.UsesImages (body :: table) j f)
    (ordinary : Coverage.Ordinary j f) : Coverage.Children j f := by
  cases done : run j f with
  | some a => exact (Coverage.Receipts.of_spec (post:=fun _ => True) ⟨a,done,trivial⟩).children
  | none =>
    obtain ⟨x,node,why⟩ := missing_iff.mp done
    cases e : x.before <;> rw [e] at why
    · exact False.elim (Bool.noConfusion (why.symm.trans (ordinary node)))
    obtain ⟨_,path,bad⟩ := why
    have known := live node
    rw [← node.images] at known
    rcases known with empty | member
    · exact (strict (code:=[]) rfl empty path bad).elim
    rcases List.mem_cons.mp member with pool | listed
    · exact (strict cert pool path bad).elim
    have ok := List.all_eq_true.mp checked _ listed
    exact (supported (InstructionScan.reachedBlock (rule:=fun _ => Coverage.opcode)
      ok (fun _ => rfl) rfl path) bad).elim

theorem leaf (cert : localOnly code = true) (installed : j.ledger.code f.codeAt = code)
    (ordinary : Calls.precompile f.codeAt = false) : ∃ a, run j f = some a := by
  have localStep : ∀ {p}, Coverage.Reached (start j f) p →
      Coverage.localOpcode (opcode p) = true :=
    fun {_} path => InstructionScan.reachedBlock (rule:=fun _ => Coverage.localOpcode)
      cert (fun _ => rfl) installed path
  have only : ∀ {k g}, Coverage.Descendant j f k g → k = j ∧ g = f := by
    intro k g node
    induction node with
    | root => exact ⟨rfl,rfl⟩
    | enter _ path move ih =>
      obtain ⟨rfl,rfl⟩ := ih
      have op := localStep path
      have parsed := (Calls.entered (entered_step move)).opcode
      unfold Calls.parse at parsed
      unfold opcode image at op
      split at parsed <;> first | contradiction |
        simp_all only [Coverage.localOpcode,bne_self_eq_false,Bool.and_false,Bool.false_and,Bool.false_eq_true]
  cases done : run j f with
  | some a => exact ⟨a,rfl⟩
  | none =>
    obtain ⟨x,node,why⟩ := missing_iff.mp done
    obtain ⟨rfl,rfl⟩ := only node
    cases e : x.before <;> rw [e] at why
    · exact False.elim (Bool.noConfusion (why.symm.trans ordinary))
    have ok := localStep why.2.1
    simp only [Coverage.localOpcode,Bool.and_eq_true] at ok
    exact (supported ok.1.1.1 why.2.2).elim

end Hence.IR.Auto.FrameSupport

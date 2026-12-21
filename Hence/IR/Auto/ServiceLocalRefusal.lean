import Hence.IR.Auto.InstructionScan
import Hence.IR.Auto.ServicePerform
import Hence.World.PeerGuard
import Hence.World.CodeProbe

/-! A local refusal (depth or value) never starts a child. Locate it on
    the actual frame path and validate the continuation at its exact PC.
    Ignore nested refusals when the caller consumes a child outcome. -/
namespace Hence.IR.Auto.ServiceLocalRefusal
open World World.Execution
open ServicePayout (checkedTransfer checkedSend)
attribute [local irreducible] step run eval
set_option maxHeartbeats 500000

def word (c : Bytes) (gas reject : Nat) : Bool :=
  Region.sees c (gas+2) [.op 0x15,.lit 1 32,.op 0x3d,.op 0x10,.op 0x17,.lit 1 reject,.op 0x57]

inductive Handler where
  | status
  | word
  | boolean
  deriving DecidableEq, Repr

def Handler.cost : Handler → Nat
  | .status => 21
  | .word => 32
  | .boolean => 46

/-- Shared by the static policy and the dynamic probe. PC denotes the
    CALL-family opcode, not an address supplied by the compiler. -/
def handler (c : Bytes) (reject pc : Nat) : Option Handler :=
  if checkedSend c pc reject then some .status
  else if pc = 0 then none
  else if word c (pc-1) reject then some .word
  else if checkedTransfer c (pc-1) reject then some .boolean
  else none

def rule (c : Bytes) (reject pc op : Nat) : Bool :=
  match op with
  | 0xf1 | 0xfa => (handler c reject pc).isSome
  | 0xf4 => false
  | _ => true

def checks (c : Bytes) (reject : Nat) : Bool := InstructionScan.scan (rule c reject) 0 0 c

/-- The dynamic part of the check. Only the boolean helper needs a
    return destination and a full output word in memory. -/
def fits (q : Process) (h : Handler) : Bool :=
  match q.cpu.stack, q.returnData with
  | 0::rest, [] =>
    match h with
    | .status => decide (rest.length ≤ 1017)
    | .word => decide (rest.length ≤ 1021)
    | .boolean =>
      match rest with
      | ret::xs => decide (xs.length ≤ 1020 ∧ 32 ≤ q.cpu.memory.length ∧ ret ∈ EVM.jumpdests (image q))
      | _ => false
  | _, _ => false

def check (q : Process) (reject : Nat) : Option Nat := do
  guard (0 < q.cpu.pc)
  let kind ← handler (image q) reject (q.cpu.pc-1)
  guard (fits q kind)
  return kind.cost

def declined (p : Process) : Bool :=
  match Calls.beginCall p with
  | .refused _ => true
  | _ => false

def find (reject : Nat) : Nat → Process → Option (Nat × Nat)
  | 0,_ => none
  | n+1,p => match step p with
    | .next q =>
      if declined p then (check q reject).map (p.cpu.pc,·)
      else find reject n q
    | .enter t =>
      if Calls.precompile t.child.codeAt then none
      else match drive t.entry n (start t.entry t.child) with
        | none => none
        | some a => find reject n (resume t a)
    | _ => none

def probe (reject fuel : Nat) (j : State) (f : Frame) := find reject fuel (start j f)

variable {reject pc cost n : Nat} {root p q : Process} {j : State} {f : Frame}

/-- Reached by local instructions and completed direct calls only. -/
def At (root : Process) (reject pc cost : Nat) : Prop :=
  ∃ p q, Coverage.Reached root p ∧ p.cpu.pc = pc ∧ declined p = true ∧
    step p = .next q ∧ check q reject = some cost

theorem find_sound (path : Coverage.Reached root p) (found : find reject n p = some (pc,cost)) :
    At root reject pc cost := by
  induction n generalizing p with
  | zero => contradiction
  | succ n ih =>
    rw [find] at found
    cases move : step p <;> rw [move] at found
    case next q =>
      dsimp only at found
      split at found
      next localCall =>
        obtain ⟨_,ok,eq⟩ := Option.map_eq_some_iff.mp found
        cases eq
        exact ⟨p,q,path,rfl,localCall,move,ok⟩
      exact ih (path.next move) found
    case enter t =>
      dsimp only at found
      split at found
      · contradiction
      next ordinary =>
        split at found
        · contradiction
        next child done =>
          exact ih (path.returned move (Coverage.Probe.completed
            (Bool.eq_false_iff.mpr ordinary) done)) found
    all_goals contradiction

theorem wordGuard {code gas} (scan : word code gas reject = true)
    (gate : Gate.Installed code reject) : PeerCall.Guard code gas reject := by
  simp only [word,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at scan
  obtain ⟨a,⟨b,c⟩,d,e,f,⟨g,h⟩,i,_⟩ := scan
  exact ⟨a,b,c,d,e,f,g,h,i,gate.gate.valid,gate.deny⟩

private theorem handled {kind : Handler} (gate : Gate.Installed (image q) reject)
    (atPC : q.cpu.pc = pc+1) (scan : handler (image q) reject pc = some kind)
    (valid : fits q kind = true) (entry : State) : eval entry q = Gate.rejected entry q kind.cost := by
  unfold fits at valid
  split at valid <;> try contradiction
  next rest stack raw =>
    unfold handler at scan
    split at scan
    next send =>
      cases scan
      exact (ServicePayout.send send gate).check entry false atPC stack (of_decide_eq_true valid)
    split at scan <;> try contradiction
    split at scan
    next read =>
      cases scan
      exact (wordGuard read gate).check entry .refused (by omega) stack raw (of_decide_eq_true valid)
    split at scan <;> try contradiction
    next transfer =>
      cases scan
      dsimp only at valid
      split at valid <;> try contradiction
      next ret xs eq =>
        obtain ⟨room,wide,dest⟩ := of_decide_eq_true valid
        exact (ServicePayout.guard transfer gate).check (ok := false) dest entry .refused
          (by omega) stack raw room wide (by simp [Transfer.accepted,stack])

theorem check_sound (gate : Gate.Installed (image q) reject)
    (ok : check q reject = some cost) (entry : State) : eval entry q = Gate.rejected entry q cost := by
  simp [check,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨pos,kind,scan,valid,rfl⟩ := ok
  exact handled gate (by omega) scan valid entry

/-- All reached calls have a statically recognized rejection path. This
    holds for every frame and every reached prefix, including resumes after
    a child and jumps to dynamic destinations. Stack and memory are checked
    separately at the actual refusal. -/
def Covers (code : Bytes) (reject : Nat) : Prop :=
  ∀ {j : State} {f : Frame} {p : Process}, j.ledger.code f.codeAt = code →
    Coverage.Reached (start j f) p →
    let op := ((image p)[p.cpu.pc]?.getD 0).toNat
    op ≠ 0xf4 ∧ ((op = 0xf1 ∨ op = 0xfa) →
      ∃ kind, handler code reject p.cpu.pc = some kind ∧
        ∀ q, image q = code → q.cpu.pc = p.cpu.pc+1 → fits q kind = true →
          check q reject = some kind.cost ∧ ∀ entry, eval entry q = Gate.rejected entry q kind.cost)

theorem covers {code} (scan : checks code reject = true) (gate : Gate.Installed code reject) :
    Covers code reject := by
  intro j f p installed path
  have ok := InstructionScan.reached (rule := rule code reject) scan (fun _ => rfl) installed path
  dsimp only
  constructor
  · intro delegated
    rw [delegated] at ok
    contradiction
  intro tag
  have seen : (handler code reject p.cpu.pc).isSome = true := by
    rcases tag with tag | tag <;> rw [tag] at ok <;> exact ok
  obtain ⟨kind,found⟩ := Option.isSome_iff_exists.mp seen
  refine ⟨kind,found,?_⟩
  intro q img pc valid
  constructor
  · simp [check,guard,img,pc,found,valid]
  · rw [← img] at gate found
    exact handled gate pc found valid

theorem cause (found : declined p = true) :
    ∃ m, Calls.parse ((image p)[p.cpu.pc]?.getD 0) p.cpu.stack = .call m ∧
      (p.journal.depth + 1 > 1024 ∨ p.journal.ledger.balance p.env.owner < m.transfer) := by
  unfold declined at found
  split at found <;> try contradiction
  next _ h =>
    unfold Calls.beginCall at h
    dsimp only at h
    split at h <;> try contradiction
    next msg op =>
      simp only [Calls.invoke] at h
      split at h <;> try contradiction
      split at h <;> try contradiction
      split at h <;> try contradiction
      exact ⟨msg,op,by assumption⟩

def Refused (j : State) (f : Frame) (reject pc cost : Nat) : Prop :=
  (∃ fuel, probe reject fuel j f = some (pc,cost)) ∨ At (start j f) reject pc cost

theorem Refused.sound {body} (found : Refused j f reject pc cost)
    (gate : Gate.Installed body reject) (img : j.ledger.code f.codeAt = body)
    (native : Calls.precompile f.codeAt = false) :
    ∃ o, run j f = some o ∧ o.exit.success = false ∧
      ∃ p q, Coverage.Reached (start j f) p ∧ p.cpu.pc = pc ∧ declined p = true ∧
        step p = .next q ∧ Gate.rejected j q cost = some o ∧ o.observed = p.observations := by
  have located : At (start j f) reject pc cost := by
    rcases found with ⟨fuel,h⟩ | path
    · exact find_sound .start h
    exact path
  obtain ⟨p,q,path,atPC,refused,move,ok⟩ := located
  have reached := path.next move
  have installed : Gate.Installed (image q) reject := by
    rw [reached.same,show image (start j f) = body from img]
    exact gate
  have ran := (reached.eval_eq j).trans (check_sound installed ok j)
  unfold Gate.rejected at ran ⊢
  split at ran <;> exact ⟨_,run_of_path native (.refl _) ran,rfl,p,q,path,atPC,refused,
    move,by split <;> first | rfl | contradiction,historyNext move⟩

end Hence.IR.Auto.ServiceLocalRefusal

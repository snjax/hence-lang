import Hence.IR.Auto.InstructionScan
import Hence.IR.Auto.StackLimit
import Hence.IR.Auto.ServicePerform
import Hence.World.PeerGuard
import Hence.IR.Auto.FrameSearch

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

def Handler.cost (kind : Handler) (q : Process) : Nat :=
  match kind with
  | .status => 21
  | .word => 32
  | .boolean => 46 + EVM.expand q.cpu.memory 0 32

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

/-- Proved for every reached refusal by StackLimit.refused. The probe also
    checks these conditions when run on arbitrary input processes. -/
def fits (q : Process) : Bool :=
  match q.cpu.stack, q.returnData with
  | 0::rest, [] => decide (rest.length ≤ 1021)
  | _, _ => false

def check (q : Process) (reject : Nat) : Option Nat := do
  guard (0 < q.cpu.pc)
  let kind ← handler (image q) reject (q.cpu.pc-1)
  guard (fits q)
  return kind.cost q

def declined (p : Process) : Bool :=
  match Calls.beginCall p with
  | .refused _ => true
  | _ => false

def localEdge (reject : Nat) : FrameSearch.Edge → Option (Nat × Nat)
  | .localStep p q =>
    if declined p then (check q reject).map (p.cpu.pc,·) else none
  | .halted .. | .returned .. => none

def find (reject : Nat) := FrameSearch.find (localEdge reject)

def probe (reject fuel : Nat) (j : State) (f : Frame) := find reject fuel (start j f)

variable {reject pc cost n : Nat} {root p q : Process} {j : State} {f : Frame}

/-- Reached by local instructions and completed direct calls only. -/
def At (root : Process) (reject pc cost : Nat) : Prop :=
  ∃ p q, Coverage.Reached root p ∧ p.cpu.pc = pc ∧ declined p = true ∧
    step p = .next q ∧ check q reject = some cost

theorem find_sound (path : Coverage.Reached root p) (found : find reject n p = some (pc,cost)) :
    At root reject pc cost := by
  obtain ⟨edge,reached,ok⟩ := FrameSearch.sound path found
  cases edge with
  | halted | returned => contradiction
  | localStep p q =>
    obtain ⟨path,move⟩ := reached
    simp [localEdge] at ok
    obtain ⟨refused,checked,rfl⟩ := ok
    exact ⟨p,q,path,rfl,refused,move,checked⟩

theorem wordGuard {code gas} (scan : word code gas reject = true)
    (gate : Gate.Installed code reject) : PeerCall.Guard code gas reject := by
  simp only [word,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at scan
  obtain ⟨a,⟨b,c⟩,d,e,f,⟨g,h⟩,i,_⟩ := scan
  exact ⟨a,b,c,d,e,f,g,h,i,gate.gate.valid,gate.deny⟩

/-- Read the post-copy memory, just like MLOAD. A successful CALL can
    return 32 bytes and still copy fewer than 32 bytes into the buffer. -/
def Handler.rejects (kind : Handler) (q : Process) (ex : Exit) : Bool :=
  !ex.success || match kind with
    | .status => false
    | .word => decide ((Calls.data ex).length < 32)
    | .boolean => decide ((Calls.data ex).length < 32 ∨ EVM.read 32 q.cpu.memory ≠ 1)

theorem Handler.failed {ex : Exit} (kind : Handler) (q : Process) (failed : ex.success = false) :
    kind.rejects q ex = true := by simp [rejects,failed]

theorem rejects {kind : Handler} {ex : Exit} {rest : List Nat}
    (gate : Gate.Installed (image q) reject)
    (atPC : q.cpu.pc = pc+1) (scan : handler (image q) reject pc = some kind)
    (stack : q.cpu.stack = (if ex.success then 1 else 0)::rest)
    (raw : q.returnData = Calls.data ex) (room : rest.length ≤ 1021)
    (bad : kind.rejects q ex = true) (entry : State) :
    eval entry q = Gate.rejected entry q (kind.cost q) := by
  unfold handler at scan
  split at scan
  next send =>
    cases scan
    simp [Handler.rejects] at bad
    rw [bad] at stack
    exact (ServicePayout.send send gate).check entry false atPC stack (Nat.le_trans room (by decide))
  split at scan <;> try contradiction
  split at scan
  next read =>
    cases scan
    rw [(wordGuard read gate).check entry ex (by omega) stack raw room,PeerCall.settle,PeerCall.result_eq]
    simp [Handler.rejects] at bad
    rcases bad with failure | short
    · simp [failure] <;> rfl
    · simp [Nat.not_le_of_gt short] <;> rfl
  split at scan <;> try contradiction
  next transfer =>
    cases scan
    apply (ServicePayout.guard transfer gate).rejects entry ex (by omega) stack raw room
    intro accepted
    rw [Transfer.accepted,stack,raw] at accepted
    simp [Handler.rejects] at bad
    rcases bad with failure | short | word
    · simp [failure] at accepted
    · exact (Nat.not_le_of_gt short) accepted.2.1
    · exact word accepted.2.2

private theorem handled {kind : Handler} (gate : Gate.Installed (image q) reject)
    (atPC : q.cpu.pc = pc+1) (scan : handler (image q) reject pc = some kind)
    (valid : fits q = true) (entry : State) : eval entry q = Gate.rejected entry q (kind.cost q) := by
  unfold fits at valid
  split at valid <;> try contradiction
  next rest stack raw =>
    exact rejects (ex := .refused) gate atPC scan stack raw
      (of_decide_eq_true valid) (kind.failed q rfl) entry

theorem check_sound (gate : Gate.Installed (image q) reject)
    (ok : check q reject = some cost) (entry : State) : eval entry q = Gate.rejected entry q cost := by
  simp [check,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨pos,kind,scan,valid,rfl⟩ := ok
  exact handled gate (by omega) scan valid entry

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

/-- The static scan covers all reached instructions, not only the calls
    taken on fixture inputs. Each actual local refusal is guaranteed to
    meet the rejection rule with no memory, stack or return PC premises. -/
def Covers (code : Bytes) (reject : Nat) : Prop :=
  ∀ {j : State} {f : Frame} {p : Process}, j.ledger.code f.codeAt = code →
    Coverage.Reached (start j f) p →
    let op := ((image p)[p.cpu.pc]?.getD 0).toNat
    op ≠ 0xf4 ∧ ((op = 0xf1 ∨ op = 0xfa) →
      ∃ kind, handler code reject p.cpu.pc = some kind ∧
        ∀ q, Calls.beginCall p = .refused q →
          step p = .next q ∧ check q reject = some (kind.cost q) ∧
            ∀ entry, eval entry q = Gate.rejected entry q (kind.cost q))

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
  intro q refused
  obtain ⟨_,move,pc,raw,xs,stack,room⟩ := StackLimit.refused path refused
  have valid : fits q = true := by simp [fits,stack,raw]; omega
  have img : image q = code := (path.next move).same.trans installed
  refine ⟨move,?_,?_⟩
  · simp [check,guard,img,pc,found,valid]
  · rw [← img] at gate found
    exact handled gate pc found valid

/-- Bridge from the small-step semantics to Refused.sound and the DSL
    relation. No fuel or separate dynamic-handler certificate is needed. -/
theorem Covers.refused {code} (all : Covers code reject)
    (installed : j.ledger.code f.codeAt = code)
    (path : Coverage.Reached (start j f) p) (refusal : Calls.beginCall p = .refused q) :
    ∃ cost, Refused j f reject p.cpu.pc cost ∧ eval j q = Gate.rejected j q cost := by
  obtain ⟨allowed,site⟩ := all installed path
  have tag := (StackLimit.refused path refusal).1
  obtain ⟨kind,_,accepts⟩ := site (by rcases tag with x | x | x; exact .inl x; contradiction; exact .inr x)
  obtain ⟨move,checked,settles⟩ := accepts q refusal
  exact ⟨kind.cost q,.inr ⟨p,q,path,rfl,by simp [declined,refusal],move,checked⟩,settles j⟩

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

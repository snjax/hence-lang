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

/-- Return the rejection cost after validating both instructions and
    their stack and memory conditions. No parent receipt is inspected. -/
def check (q : Process) (reject : Nat) : Option Nat :=
  let c := image q
  let pc := q.cpu.pc
  match q.cpu.stack, q.returnData with
  | 0::rest, [] =>
    if decide (1 ≤ pc ∧ rest.length ≤ 1017) && checkedSend c (pc-1) reject then some 21
    else if decide (2 ≤ pc ∧ rest.length ≤ 1021) && word c (pc-2) reject then some 32
    else match rest with
      | ret::xs =>
        if decide (2 ≤ pc ∧ xs.length ≤ 1020 ∧ 32 ≤ q.cpu.memory.length ∧ ret ∈ EVM.jumpdests c) &&
            checkedTransfer c (pc-2) reject then some 46 else none
      | _ => none
  | _, _ => none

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

theorem check_sound (gate : Gate.Installed (image q) reject)
    (ok : check q reject = some cost) (entry : State) : eval entry q = Gate.rejected entry q cost := by
  unfold check at ok
  dsimp only at ok
  split at ok <;> try contradiction
  next rest stack raw =>
    split at ok
    next send =>
      cases ok
      simp only [Bool.and_eq_true,decide_eq_true_eq] at send
      obtain ⟨⟨pc,room⟩,scan⟩ := send
      exact (ServicePayout.send scan gate).check entry false (by omega) stack room
    split at ok
    next read =>
      cases ok
      simp only [Bool.and_eq_true,decide_eq_true_eq] at read
      obtain ⟨⟨pc,room⟩,scan⟩ := read
      exact (wordGuard scan gate).check entry .refused (by omega) stack raw room
    split at ok <;> try contradiction
    next ret xs eq =>
      split at ok <;> try contradiction
      next transfer =>
        cases ok
        simp only [Bool.and_eq_true,decide_eq_true_eq] at transfer
        obtain ⟨⟨pc,room,wide,valid⟩,scan⟩ := transfer
        exact (ServicePayout.guard scan gate).check (ok := false) valid entry .refused
          (by omega) stack raw room wide (by simp [Transfer.accepted,stack])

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

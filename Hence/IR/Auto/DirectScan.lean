import Hence.IR.Auto.InstructionScan

/-! A legal JUMPDEST in inline data can make the block policy too strong.
    Check an initial region with a second policy that certifies every
    fallthrough and taken edge. Execution, jump decoding, CODESIZE and
    CODECOPY all use the complete installed image. -/
namespace Hence.IR.Auto.InstructionScan
open World World.Execution

namespace Direct

private def jump (op : Nat) := op == 0x56 || op == 0x57

-- A fallthrough conveys an immediate only for PUSH1–PUSH32. A taken
-- jump gets its PC from the old top of stack, including when both
-- successors have the same numerical address.
private def Next (code : Bytes) (f : EVM.Frame) (op : Nat) (b : EVM.Frame) :=
  (b.pc = f.pc+1+EVM.width op ∧ endsBlock op = false ∧
    (0 < EVM.width op → b.stack.head? = some (EVM.read (EVM.width op) (code.drop (f.pc+1))))) ∨
  (jump op = true ∧ f.stack.head? = some b.pc)

private def Pure (code : Bytes) (f : EVM.Frame) (op : Nat) : EVM.Action → Prop
  | .next _ b => Next code f op b
  | _ => True

set_option maxHeartbeats 800000 in
private theorem pureMove (code : Bytes) (i : EVM.Input) (f : EVM.Frame) :
    Pure code f (code[f.pc]?.getD 0).toNat (EVM.step code i f) := by
  unfold EVM.step
  dsimp only
  generalize (code[f.pc]?.getD 0).toNat = op
  split <;> first | exact True.intro | exact Or.inl ⟨rfl,rfl,fun h => False.elim (Nat.lt_irrefl 0 h)⟩ | skip
  all_goals repeat' first
    | exact True.intro
    | exact Or.inl ⟨rfl,rfl,fun h => False.elim (Nat.lt_irrefl 0 h)⟩
    | exact Or.inr ⟨rfl,by solve | simp_all only [List.head?_cons]⟩
    | split
  all_goals refine Or.inl ⟨?_,?_,?_⟩
  all_goals first
    | rfl
    | exact congrArg (f.pc + 1 + ·) (Nat.eq_zero_of_not_pos (by assumption)).symm
    | (simp only [endsBlock, decide_eq_false_iff_not]; unfold EVM.width at *; split at * <;> omega)
    | (intro; rfl)
    | (intro; contradiction)

private def ExtraMove (f : EVM.Frame) (op : Nat) : EVM.Storage.Action → Prop
  | .next _ _ b _ => b.pc = f.pc + 1 ∧ EVM.width op = 0 ∧ endsBlock op = false
  | _ => True

private theorem extraMove (op : Nat) (e : EVM.Storage.Env) (f : EVM.Frame) (s : EVM.Storage.State) :
    ExtraMove f op (EVM.Storage.extra op e f s) := by
  unfold EVM.Storage.extra
  dsimp only
  split <;> first | exact True.intro | exact ⟨rfl,rfl,rfl⟩ | skip
  all_goals repeat' first | exact True.intro | exact ⟨rfl,rfl,rfl⟩ | split
  all_goals simp only [ExtraMove,endsBlock,decide_eq_false_iff_not,EVM.width] <;> grind only

private theorem storageMove {code : Bytes} {i : EVM.Input} {e : EVM.Storage.Env}
    {f b : EVM.Frame} {s t : EVM.Storage.State} {cost guard : Nat}
    (move : EVM.Storage.step code i e f s = .next cost guard b t) :
    Next code f (code[f.pc]?.getD 0).toNat b := by
  have hp := pureMove code i f
  unfold EVM.Storage.step at move
  cases act : EVM.step code i f <;> rw [act] at move <;> try contradiction
  · cases move; rw [act] at hp; exact hp
  have hx := extraMove (code[f.pc]?.getD 0).toNat e f s
  dsimp only at move
  rw [move] at hx
  obtain ⟨eq,zero,ok⟩ := hx
  apply Or.inl
  simp [eq,zero,ok]

private theorem extraStop {p : Process} (h : endsBlock (opcode p) = true) :
    extra p = .unsupported := by
  have h := of_decide_eq_true h
  unfold extra Calls.beginCall Calls.parse
  dsimp only
  unfold opcode image at *
  rcases h with h|h|h|h|h <;> rw [h] <;> rfl

private theorem extraPush {p : Process} (h : 0 < EVM.width (opcode p)) :
    extra p = .unsupported := by
  have absent : Calls.parse ((image p)[p.cpu.pc]?.getD 0) p.cpu.stack = .unsupported := by
    unfold Calls.parse
    unfold opcode EVM.width at h
    split at h <;> try omega
    split <;> first | rfl | omega
  have bad : Calls.beginCall p = .unsupported := by
    unfold Calls.beginCall
    dsimp only
    unfold image at absent
    rw [absent]
  unfold extra
  dsimp only
  unfold opcode EVM.width at h
  split at h <;> try omega
  split <;> try omega
  rw [bad]

private theorem stepMove {p q : Process} (move : step p = .next q) :
    Next (image p) p.cpu (opcode p) q.cpu := by
  unfold step at move
  split at move
  · rename_i _ _ _ _ raw
    unfold advance at move
    split at move <;> cases move
    exact storageMove raw
  · split at move <;> contradiction
  · contradiction
  · refine Or.inl ⟨extra_destination move, Bool.eq_false_iff.mpr ?_, ?_⟩ <;> intro h
    · rw [extraStop h] at move; contradiction
    · rw [extraPush h] at move; contradiction

-- The caller resumes after its CALL. Neither a call result nor a word
-- from the child stack can witness a literal jump target.
private theorem returnMove {p : Process} {t : Call} (move : step p = .enter t) (a : Outcome) :
    Next (image p) p.cpu (opcode p) (resume t a).cpu := by
  have parsed := (Calls.entered (entered_step move)).opcode
  unfold Calls.parse at parsed
  refine Or.inl ⟨call_destination move a,?_⟩
  unfold opcode image
  split at parsed <;> first | contradiction | (rename_i eq _; rw [eq]; exact ⟨rfl,fun h => False.elim (Nat.lt_irrefl 0 h)⟩)

private def instruction (code : Array UInt8) (pc : Nat) := (code[pc]?.getD 0).toNat

private def target (code : Array UInt8) (ds : Array Bool) (cut x : Nat) :=
  decide (x < cut) && !jump (instruction code x) && ds[x]?.getD false

-- Only a fallthrough from PUSH can enter a jump in this region. Taken
-- edges must land at a decoded JUMPDEST strictly inside the same region.
private def direct (code : Array UInt8) (ds : Array Bool) (cut pc op : Nat) :=
  let next := pc+1+EVM.width op
  decide (next < cut) &&
    (!jump (instruction code next) || (decide (0 < EVM.width op) &&
      target code ds cut (EVM.read (EVM.width op) (code.extract (pc+1) next).toList)))

private def policy (allow : Policy) (code : Array UInt8) (ds : Array Bool) (cut pc op : Nat) :=
  decide (cut ≤ pc) || (allow pc op && (endsBlock op || direct code ds cut pc op))

private def targets (code : Bytes) : Array Bool :=
  (EVM.jumpdests code).foldl (fun a i => a.setIfInBounds i true) (Array.replicate code.length false)

/-- A proposed bound is checked against the full instruction stream.
    A PUSH spanning the bound would fail the fallthrough check. -/
def verifies (allow : Policy) (code : Bytes) (cut : Nat) :=
  decide (cut ≤ code.length) && (decide (0 < cut) && !jump (instruction code.toArray 0) &&
    scan (policy allow code.toArray (targets code) cut) 0 0 code)

-- Choose the last terminator preceding the first policy violation.
-- Soundness of reached is independent of this heuristic.
private def guess (allow : Policy) : Nat → Nat → Nat → Bytes → Nat
  | _,_,last,[] => last
  | pc,0,last,b :: bs =>
    if allow pc b.toNat then guess allow (pc+1) (EVM.width b.toNat) (if endsBlock b.toNat then pc+1 else last) bs
    else last
  | pc,k+1,last,_ :: bs => guess allow (pc+1) k last bs

def check (allow : Policy) (code : Bytes) := verifies allow code (guess allow 0 0 0 code)

private def Good (code : Bytes) (ds : Array Bool) (cut : Nat) (f : EVM.Frame) :=
  f.pc < cut ∧ (jump (instruction code.toArray f.pc) = true →
    ∃ x, f.stack.head? = some x ∧ target code.toArray ds cut x = true)

variable {code : Bytes} {ds : Array Bool} {cut : Nat} {rule : Policy}

private theorem readTake (n : Nat) (bs : Bytes) : EVM.read n (bs.take n) = EVM.read n bs := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih => cases bs <;> simp [EVM.read,ih]

private theorem allowed {f : EVM.Frame} (ok : Good code ds cut f)
    (checked : policy rule code.toArray ds cut f.pc (instruction code.toArray f.pc) = true) :
    rule f.pc (instruction code.toArray f.pc) = true ∧
      (endsBlock (instruction code.toArray f.pc) = false → direct code.toArray ds cut f.pc (instruction code.toArray f.pc) = true) := by
  simp [policy,Nat.not_le.mpr ok.1] at checked
  exact ⟨checked.1,fun last => by simpa [last] using checked.2⟩

private theorem keep {f b : EVM.Frame} (ok : Good code ds cut f)
    (checked : policy rule code.toArray ds cut f.pc (instruction code.toArray f.pc) = true)
    (move : Next code f (instruction code.toArray f.pc) b) : Good code ds cut b := by
  rcases move with ⟨eq,go,stack⟩ | ⟨took,head⟩
  · have next := (allowed ok checked).2 go
    simp only [direct, Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at next
    unfold Good
    rw [eq]
    refine ⟨next.1,fun branch => ?_⟩
    rcases next.2 with no | ⟨push,valid⟩
    · exact False.elim (Bool.noConfusion (no.symm.trans branch))
    simp only [Array.toList_extract, List.toList_toArray, List.extract_eq_take_drop, Nat.add_sub_cancel_left,readTake] at valid
    exact ⟨_,stack push,valid⟩
  · obtain ⟨x,has,valid⟩ := ok.2 took
    have eq := Option.some.inj (has.symm.trans head)
    subst x
    simp only [target, Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at valid
    exact ⟨valid.1.1,fun h => False.elim (Bool.noConfusion (valid.1.2.symm.trans h))⟩

theorem reached {p : Process} {j : State} {f : Frame}
    (checked : verifies rule code cut = true) (zero : ∀ i, rule i 0 = true)
    (installed : j.ledger.code f.codeAt = code) (path : Coverage.Reached (start j f) p) :
    rule p.cpu.pc ((image p)[p.cpu.pc]?.getD 0).toNat = true := by
  simp only [verifies,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at checked
  have checked := checked.2
  have tests : ∀ {r}, Coverage.Reached (start j f) r →
      policy rule code.toArray (targets code) cut r.cpu.pc (instruction code.toArray r.cpu.pc) = true := by
    intro r h
    have ok := InstructionScan.reached checked.2 (fun i => by simp [policy,zero,endsBlock]) installed h
    rw [h.same.trans installed] at ok
    simpa only [instruction,List.getElem?_toArray] using ok
  rw [path.same.trans installed]
  suffices Good code (targets code) cut p.cpu from by
    simpa only [instruction,List.getElem?_toArray] using (allowed this (tests path)).1
  induction path with
  | start => exact ⟨checked.1.1,fun h => False.elim (Bool.noConfusion (checked.1.2.symm.trans h))⟩
  | next h move ih =>
    have n := stepMove move
    unfold opcode at n
    rw [h.same.trans installed] at n
    exact keep ih (tests h) (by simpa only [instruction,List.getElem?_toArray] using n)
  | @returned _ _ a h move _ ih =>
    have n := returnMove move a
    unfold opcode at n
    rw [h.same.trans installed] at n
    exact keep ih (tests h) (by simpa only [instruction,List.getElem?_toArray] using n)

end Direct

/-- Try all block entries first, so dynamic jumps need no special handling
    when the full set of destinations already satisfies the policy. -/
def accepts (rule : Policy) (code : Bytes) := blocks rule code || Direct.check rule code

theorem reachedImage {rule : Policy} {code : Bytes} {p : Process} {j : State} {f : Frame}
    (checked : accepts rule code = true) (zero : ∀ i, rule i 0 = true)
    (installed : j.ledger.code f.codeAt = code) (path : Coverage.Reached (start j f) p) :
    rule p.cpu.pc ((image p)[p.cpu.pc]?.getD 0).toNat = true := by
  rcases Bool.or_eq_true_iff.mp checked with block | direct
  · exact reachedBlock block zero installed path
  unfold Direct.check at direct
  exact Direct.reached direct zero installed path

end Hence.IR.Auto.InstructionScan

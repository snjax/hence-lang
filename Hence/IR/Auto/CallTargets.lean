import Hence.World.TailCheck
import Hence.World.CodeDirect
import Hence.IR.Auto.FrameSupport
import Hence.Proof.Bundle.Network

/-! Resolve CALL-family destinations across stack shuffles, conditionals and
    jumps. Each continuation checks the actual instruction stream from PC 0.
    Unknown destinations and an exhausted analysis budget fail closed. -/
namespace Hence.IR.Auto.CallTargets
open World World.Execution EVM.TailCheck

private def permits (keys : List Address) (op : Nat) (xs : Stack) :=
  if op == 0xf1 || op == 0xf4 || op == 0xfa then
    match xs[1]? with
    | some (some a) => keys.contains (Fin.ofNat _ a)
    | _ => false
  else true

-- Preserve the 256-bit result only for two known operands.
private def fold (fn : Nat → Nat → Nat) (xs : Stack) : Option Nat :=
  match xs with
  | some x :: some y :: _ => some (fn x y % EVM.modulus)
  | _ => none

-- Each comparison has exactly two possible words. Visit both, even when
-- one of them appears infeasible from a previous comparison.
private def flag (xs : Stack) (go : Stack → Bool) :=
  go (some 0 :: xs) && go (some 1 :: xs)

private def branch (code : Bytes) (pc op : Nat) (xs : Stack) (k : Nat → Stack → Bool) : Bool :=
  let go := k (pc+1)
  match op with
  | 0x01 => go (fold (· + ·) xs :: xs.drop 2)
  | 0x02 => go (fold (· * ·) xs :: xs.drop 2)
  | 0x10 | 0x11 | 0x12 | 0x13 | 0x14 => flag (xs.drop 2) go
  | 0x15 => flag (xs.drop 1) go
  | 0x35 => go (none :: xs.drop 1)
  | 0x36 => go (none :: xs)
  | 0x37 => go (xs.drop 3)
  | 0xf4 => go (none :: xs.drop 6)
  | _ => EVM.TailCheck.branch code 0 pc op xs k

-- A depth bound alone could permit an exponential amount of work. Charge
-- every branch point separately, including the two comparison results.
private def charge (op : Nat) := if op = 0x57 ∨ 0x10 ≤ op ∧ op ≤ 0x15 then 1 else 0

private def walk (keys : List Address) (code : Bytes) : Nat → Nat → Nat → Stack → Bool
  | 0, _, _, _ => false
  | depth+1, splits, pc, xs =>
    let op := (code[pc]?.getD 0).toNat
    permits keys op xs && decide (charge op ≤ splits) &&
      branch code pc op xs (walk keys code depth (splits - charge op))

/-- The fast path also handles arbitrary loops. The fallback explores up
    to 64 instructions and eight binary splits along each path. -/
def checks (keys : List Address) (code : Bytes) :=
  Coverage.Direct.checks keys code || FrameSupport.localOnly code || walk keys code 64 8 0 []

/-- Check the entire installed table, including unreachable peers. Duplicate
    entries could make the installation premise contradictory. -/
def closed (table : List (Address × Bytes)) :=
  let keys := table.map Prod.fst
  decide keys.Nodup && table.all fun (addr, code) =>
    !Calls.precompile addr && FrameSupport.accepts code && checks keys code

variable {xs : Stack} {p : Process} {k : Nat → Stack → Bool}

private theorem folded (fn : Nat → Nat → Nat) {x y : Nat} {ys : List Nat}
    (fit : Fits xs (x::y::ys)) :
    Fits (fold fn xs :: xs.drop 2) (fn x y % EVM.modulus :: ys) := by
  rintro (_|i) n h
  · change some (fold fn xs) = some (some n) at h
    unfold fold at h
    split at h <;> try (cases Option.some.inj h; done)
    obtain rfl := Option.some.inj (fit 0 _ rfl)
    obtain rfl := Option.some.inj (fit 1 _ rfl)
    exact Option.some.inj h
  exact fit.drop 2 i n h

private theorem flagged {ys : List Nat} {go : Stack → Bool}
    (test : Prop) [Decidable test] (ok : flag xs go = true) (fit : Fits xs ys) :
    ∃ zs, go zs = true ∧ Fits zs (EVM.flag test :: ys) := by
  unfold EVM.flag
  obtain ⟨zero,one⟩ := Bool.and_eq_true_iff.mp ok
  split
  · exact ⟨_,one,by rintro (_|i) _ h; exact Option.some.inj h; exact fit i _ h⟩
  exact ⟨_,zero,by rintro (_|i) _ h; exact Option.some.inj h; exact fit i _ h⟩

private theorem advanceFlag {ys : List Nat} {cost guard : Nat} {j : State}
    {test : Prop} [Decidable test] (ok : flag xs (k (p.cpu.pc+1)) = true) (fit : Fits xs ys) :
    Tail.After p k (advance p cost guard
      ⟨p.cpu.pc+1,EVM.flag test :: ys,p.cpu.memory⟩ j) := by
  obtain ⟨zs,pass,fits⟩ := flagged test ok fit
  exact Tail.advanced pass fits

private theorem delegate (op : opcode p = 0xf4) (ok : k (p.cpu.pc+1) (none::xs.drop 6) = true)
    (fit : Fits xs p.cpu.stack) : Tail.After p k (step p) := by
  unfold opcode at op
  rw [step,EVM.Storage.step,EVM.step]
  dsimp only
  rw [op]
  change Tail.After p k (Execution.extra p)
  rw [Execution.extra]
  dsimp only
  rw [op]
  change Tail.After p k (Tail.callAction (Calls.beginCall p))
  unfold Calls.beginCall
  dsimp only
  split <;> try exact True.intro
  next msg parsed =>
    change Calls.parse ((image p)[p.cpu.pc]?.getD 0) p.cpu.stack = .call msg at parsed
    unfold Calls.parse at parsed
    rw [op] at parsed
    split at parsed <;> try contradiction
    all_goals
      rename_i st
      rw [st] at fit
      cases parsed
      exact Tail.invoked _ ok (fit.drop 6)

private theorem progress (ok : branch (image p) p.cpu.pc (opcode p) xs k = true)
    (fit : Fits xs p.cpu.stack) : Tail.After p k (step p) := by
  unfold branch at ok
  dsimp only at ok
  split at ok
  rotate_right 2
  · exact delegate (by assumption) ok fit
  · exact Tail.progress (size:=0) ok fit
  case h_11 op => -- CALLDATACOPY
    unfold opcode at op
    rw [step,EVM.Storage.step,EVM.step]
    dsimp only
    rw [op]
    change Tail.After p k (Execution.extra p)
    rw [Execution.extra]
    dsimp only
    rcases eq : p.cpu.stack with _|⟨x,_|⟨y,_|⟨z,ys⟩⟩⟩ <;>
      rw [op] <;> try exact True.intro
    rw [eq] at fit
    change Tail.After p k (copy p _ _ _ _ _)
    unfold copy
    dsimp only
    split
    · exact True.intro
    exact Tail.advanced ok (fit.drop 3)
  all_goals
    rename_i op
    unfold opcode at op
    rcases eq : p.cpu.stack with _|⟨x,_|⟨y,ys⟩⟩ <;>
      rw [eq] at fit <;>
      (rw [step,EVM.Storage.step,EVM.step]; dsimp only; rw [op,eq]) <;>
      try exact True.intro
  · exact Tail.advanced ok (folded (· + ·) fit)
  · exact Tail.advanced ok (folded (· * ·) fit)
  iterate 5 exact advanceFlag ok (fit.drop 2)
  iterate 2 exact advanceFlag ok (fit.drop 1)
  iterate 2 exact Tail.advanced ok ((fit.drop 1).unknown _)
  all_goals exact Tail.advanced ok (fit.unknown _)

variable {keys : List Address} {j : State} {f : Frame} {ticket : Call}

private def Seen (keys : List Address) (p : Process) : Prop :=
  ∃ depth splits xs, walk keys (image p) depth splits p.cpu.pc xs = true ∧ Fits xs p.cpu.stack

private theorem seen (ok : walk keys (j.ledger.code f.codeAt) 64 8 0 [] = true)
    (path : Coverage.Reached (start j f) p) : Seen keys p := by
  induction path with
  | start => exact ⟨64,8,[],ok,by simp [Fits]⟩
  | @next prev next _ move ih =>
    obtain ⟨_|n,s,xs,h,fit⟩ := ih
    · contradiction
    rw [walk] at h
    have ready := progress (Bool.and_eq_true_iff.mp h).2 fit
    rw [move] at ready
    obtain ⟨_,ys,accepted,fits⟩ := ready
    unfold Seen
    rw [next_image move]
    exact ⟨n,_,ys,accepted,fits⟩
  | @returned prev t a _ move ran ih =>
    obtain ⟨_|n,s,xs,h,fit⟩ := ih
    · contradiction
    rw [walk] at h
    have ready := progress (Bool.and_eq_true_iff.mp h).2 fit
    rw [move] at ready
    obtain ⟨_,ys,accepted,fits⟩ := ready a
    unfold Seen
    rw [resume_image move ran]
    exact ⟨n,_,ys,accepted,fits⟩

theorem target (checked : checks keys (j.ledger.code f.codeAt) = true)
    (path : Coverage.Reached (start j f) p) (move : step p = .enter ticket) :
    ticket.child.codeAt ∈ keys := by
  obtain ⟨called,x,stack,addr⟩ := Coverage.Direct.target_stack move
  simp only [checks,Bool.or_eq_true] at checked
  rcases checked with (direct|leaf)|walked
  · exact Coverage.Direct.target direct path move
  · have localStep : Coverage.localOpcode (opcode p) = true :=
      InstructionScan.reachedImage (rule:=fun _ => Coverage.localOpcode)
        leaf (fun _ => rfl) rfl path
    simp only [Coverage.localOpcode,Bool.and_eq_true,bne_iff_ne] at localStep
    simp [localStep.1.1.2,localStep.1.2,localStep.2] at called
  obtain ⟨_|n,s,xs,h,fit⟩ := seen walked path
  · contradiction
  rw [walk] at h
  have allowed : permits keys (opcode p) xs = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  unfold permits at allowed
  rw [ite_eq_left called] at allowed
  split at allowed <;> try contradiction
  next a known =>
    cases Option.some.inj (stack.symm.trans (fit 1 a known))
    rw [addr]
    exact List.contains_iff_mem.mp allowed

variable {table : List (Address × Bytes)}

/-- Every reached execution frame uses a checked pair of address and code,
    including a delegated frame whose storage owner is another account. -/
theorem included (cert : closed table = true) (installed : Coverage.Direct.Installed table j)
    (root : f.codeAt ∈ table.map Prod.fst) {u : State} {g : Frame}
    (node : Coverage.Descendant j f u g) : (g.codeAt, u.ledger.code g.codeAt) ∈ table := by
  have rows := (Bool.and_eq_true_iff.mp cert).2
  have member : ∀ a ∈ table.map Prod.fst, (a, j.ledger.code a) ∈ table := by
    intro a mem
    obtain ⟨⟨addr, code⟩, pair, eq⟩ := List.mem_map.mp mem
    cases eq
    simpa only [installed _ pair] using pair
  induction node with
  | root => exact member _ root
  | @enter k g p t before reached move ih =>
    rw [(before.enter reached move).images]
    exact member _ (target (Bool.and_eq_true_iff.mp (List.all_eq_true.mp rows _ ih)).2 reached move)

/-- The canonical interpreter always produces a receipt. No oracle for
    successful nested calls, gas lower bound or calldata premise is needed. -/
theorem total (cert : closed table = true) (installed : Coverage.Direct.Installed table j)
    (root : f.codeAt ∈ table.map Prod.fst) : ∃ a, run j f = some a := by
  cases done : run j f with
  | some a => exact ⟨a,rfl⟩
  | none =>
    obtain ⟨x,node,why⟩ := FrameSupport.missing_iff.mp done
    have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp cert).2 _ (included cert installed root node)
    have good := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp row).1
    have ordinary : Calls.precompile x.frame.codeAt = false := by
      simpa only [Bool.not_eq_true'] using good.1
    cases e : x.before <;> rw [e] at why
    · exact False.elim (Bool.noConfusion (why.symm.trans ordinary))
    obtain ⟨_,path,bad⟩ := why
    exact (FrameSupport.supported (InstructionScan.reachedImage (rule:=fun _ => Coverage.opcode)
      good.2 (fun _ => rfl) rfl path) bad).elim

/-- Exact post-deployment images suffice for arbitrary invocation histories. -/
theorem execute {sender : Address} {nonce : Nat} {ds : List Proof.Bundle.Item}
    (cert : Proof.Bundle.Certified sender nonce ds) (valid : closed (Proof.Bundle.images ds) = true) :
    Proof.Bundle.Executes sender ds :=
  cert.execute_of_total fun _ _ => total valid

end Hence.IR.Auto.CallTargets

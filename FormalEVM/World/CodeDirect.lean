import FormalEVM.World.CodeNetwork
import FormalEVM.World.ExecutionOps

/-! A finite network certificate for direct calls. Scan instruction boundaries
    once per image, tracking whether each of the top two stack words is a
    literal address in the installed table. Every transfer of control loses
    that information, including a jump into the middle of a call setup. -/
namespace FormalEVM.World.Execution.Coverage.Direct
open Calls

private abbrev Tags := Bool × Bool
private def clear : Tags := (false, false)

private def call (op : Nat) : Bool := op == 0xf1 || op == 0xf4 || op == 0xfa

private def update (keys : List Address) (t : Tags) (op : Nat) (args : Bytes) : Tags :=
  if 0 < EVM.width op then
    (keys.contains (Fin.ofNat _ (EVM.read (EVM.width op) args)), t.1)
  else if op = 0x5a ∨ op = 0x5f then (false, t.1)
  else clear

private def scan (keys : List Address) (t : Tags) : Nat → Bytes → Bool
  | _, [] => true
  | 0, b :: rest =>
    (!call b.toNat || t.2) &&
      scan keys (update keys t b.toNat rest) (EVM.width b.toNat) rest
  | n+1, _ :: rest => scan keys t n rest

/-- A direct target is a PUSH literal, with GAS or another PUSH providing
    the gas budget. Only the low 160 bits of a target are used by CALL. -/
def checks (keys : List Address) (code : Bytes) := scan keys clear 0 code

variable {keys : List Address} {t : Tags} {pc : Nat} {code : Bytes}

private theorem skip (k : Nat) (bs : Bytes) :
    scan keys t k bs = scan keys t 0 (bs.drop k) := by
  induction k generalizing bs with
  | zero => rfl
  | succ k ih => cases bs with
    | nil => rfl
    | cons b bs => exact ih bs

private theorem read (h : scan keys t 0 (code.drop pc) = true) :
    let op := (code[pc]?.getD 0).toNat
    (call op = true → t.2 = true) ∧
      scan keys (update keys t op (code.drop (pc+1))) 0
        (code.drop (pc+1+EVM.width op)) = true := by
  dsimp only
  simp only [← List.head?_drop, ← List.drop_drop]
  cases e : code.drop pc with
  | nil => simp [call, scan]
  | cons b bs =>
    rw [e, scan] at h
    obtain ⟨atCall, next⟩ := Bool.and_eq_true_iff.mp h
    constructor
    · intro yes
      change call b.toNat = true at yes
      simpa only [yes, Bool.not_true, Bool.false_or] using atCall
    · exact (skip _ _).symm.trans next

-- Follow the machine's JUMPDEST fold. At every destination the transfer
-- function resets both tags, so an incoming jump needs no stack assumption.
private def collect (s : Nat × Nat × List Nat) (b : UInt8) :=
  let (i,k,ds) := s
  if k = 0 then (i+1,EVM.width b.toNat,if b = 0x5b then i::ds else ds)
  else (i+1,k-1,ds)

private theorem destinations (bs : Bytes) (k : Nat) (ds : List Nat)
    (suffix : code.drop pc = bs) (checked : scan keys t k bs = true)
    (seen : ∀ d ∈ ds, checks keys (code.drop d) = true) :
    ∀ d ∈ (bs.foldl collect (pc,k,ds)).2.2, checks keys (code.drop d) = true := by
  induction bs generalizing pc k ds t with
  | nil => exact seen
  | cons b bs ih =>
    have tail : code.drop (pc+1) = bs := by rw [← List.drop_drop, suffix]; rfl
    cases k with
    | succ k => exact ih _ _ tail checked seen
    | zero =>
      have valid := checked
      rw [scan] at checked
      apply ih _ _ tail (Bool.and_eq_true_iff.mp checked).2
      split
      · intro d mem
        rcases List.mem_cons.mp mem with rfl | old
        · rw [suffix]
          subst b
          exact valid
        · exact seen d old
      · exact seen

private theorem jump (cert : checks keys code = true) (d : pc ∈ EVM.jumpdests code) :
    checks keys (code.drop pc) = true :=
  destinations code 0 [] (pc:=0) (code:=code) (t:=clear) rfl cert (by simp) pc d

private def Safe (keys : List Address) (t : Tags) (stack : List Nat) : Prop :=
  (t.1 = true → ∀ x, stack[0]? = some x → Fin.ofNat _ x ∈ keys) ∧
  (t.2 = true → ∀ x, stack[1]? = some x → Fin.ofNat _ x ∈ keys)

private theorem reset (s : List Nat) : Safe keys clear s := by simp [Safe, clear]

variable {p q : Process}

private theorem push (op : 0 < EVM.width (Execution.opcode p)) :
    step p = advance p 3 0
      ⟨p.cpu.pc+1+EVM.width (Execution.opcode p),
        EVM.read (EVM.width (Execution.opcode p)) ((image p).drop (p.cpu.pc+1)) :: p.cpu.stack,
        p.cpu.memory⟩ p.journal := by
  apply step_pure
  unfold EVM.step
  dsimp only
  unfold Execution.opcode at *
  generalize ((image p)[p.cpu.pc]?.getD 0).toNat = tag at *
  split <;> first | (rw [ite_eq_left op]) | (unfold EVM.width at op; split at op <;> omega)

private theorem pushZero (op : Execution.opcode p = 0x5f) :
    step p = advance p 2 0 ⟨p.cpu.pc+1, 0 :: p.cpu.stack, p.cpu.memory⟩ p.journal := by
  apply step_pure
  unfold EVM.step
  dsimp only
  unfold Execution.opcode at op
  rw [op]
  rfl

private theorem pushed {cost pc x} (move : step p = .next q)
    (rule : step p = advance p cost 0 ⟨pc, x :: p.cpu.stack, p.cpu.memory⟩ p.journal) :
    q.cpu.stack = x :: p.cpu.stack := by
  rw [rule, advance] at move
  split at move <;> cases move
  rfl

private theorem safe_next (safe : Safe keys t p.cpu.stack) (move : step p = .next q) :
    Safe keys (update keys t (Execution.opcode p) ((image p).drop (p.cpu.pc+1))) q.cpu.stack := by
  unfold update
  split
  next literal =>
    rw [pushed move (push literal)]
    refine ⟨?_, safe.1⟩
    intro hit x top
    cases top
    exact List.contains_iff_mem.mp hit
  split
  next special =>
    rcases special with gas | zero
    · rw [pushed move (step_gas gas)]
      exact ⟨by simp, safe.1⟩
    · rw [pushed move (pushZero zero)]
      exact ⟨by simp, safe.1⟩
  exact reset _

private theorem parsed {x : UInt8} {s : List Nat} {m : Message}
    (h : parse x s = .call m) :
    call x.toNat = true ∧ ∃ a, s[1]? = some a ∧ m.target = Fin.ofNat _ a := by
  unfold parse at h
  split at h <;> try contradiction
  all_goals cases h; constructor
  all_goals first | (simp_all only [call]; rfl) | exact ⟨_, rfl, rfl⟩

private theorem reset_call {m : Message} {x : UInt8} {s : List Nat} (h : parse x s = .call m)
    (args : Bytes) : update keys t x.toNat args = clear := by
  have called := (parsed h).1
  simp only [call, Bool.or_eq_true, beq_iff_eq] at called
  rcases called with (h|h)|h <;> rw [h] <;> rfl

private theorem tagged {j : State} {f : Frame}
    (cert : checks keys (j.ledger.code f.codeAt) = true)
    (reached : Reached (start j f) p) :
    ∃ t, scan keys t 0 ((image p).drop p.cpu.pc) = true ∧ Safe keys t p.cpu.stack := by
  induction reached with
  | start => exact ⟨clear, cert, reset _⟩
  | @next p q before move ih =>
    obtain ⟨t, h, safe⟩ := ih
    rw [next_image move]
    rcases successor move with fall | dest
    · rw [fall]
      exact ⟨_, (read h).2, safe_next safe move⟩
    · have checked : checks keys (image p) = true := by rw [before.same]; exact cert
      exact ⟨clear, jump checked dest, reset _⟩
  | @returned p ticket a before move ran ih =>
    obtain ⟨t, h, _⟩ := ih
    rw [resume_image move ran, call_destination move a]
    refine ⟨_, (read h).2, ?_⟩
    have seen := (entered (entered_step move)).opcode
    unfold image
    rw [reset_call seen]
    exact reset _

private theorem codeAt {parent child : Frame} {kind target args gas}
    (h : parent.child kind target args gas = some child) : child.codeAt = target := by
  cases kind <;> simp only [Frame.child] at h
  · split at h <;> cases h; rfl
  all_goals cases h; rfl

theorem target {j : State} {f : Frame} {ticket : Call}
    (cert : checks keys (j.ledger.code f.codeAt) = true)
    (reached : Reached (start j f) p) (move : step p = .enter ticket) :
    ticket.child.codeAt ∈ keys := by
  obtain ⟨t, h, safe⟩ := tagged cert reached
  have enter := entered (entered_step move)
  obtain ⟨called, x, stack, arg⟩ := parsed enter.opcode
  rw [codeAt enter.dispatch, arg]
  exact safe.2 ((read h).1 called) x stack

/-- Check every call instruction and every reachable or unreachable image
    in the supplied table. A leaf can have empty bytecode. -/
def closed (table : List (Address × Bytes)) : Bool :=
  catalog table && table.all (fun entry => checks (table.map Prod.fst) entry.2)

def Installed (table : List (Address × Bytes)) (j : State) : Prop :=
  ∀ entry ∈ table, j.ledger.code entry.1 = entry.2

variable {table : List (Address × Bytes)} {j : State} {f : Frame}

theorem network (cert : closed table = true) (installed : Installed table j)
    (root : f.codeAt ∈ table.map Prod.fst) : Network j f := by
  obtain ⟨checked, addresses⟩ := Bool.and_eq_true_iff.mp cert
  have member : ∀ a ∈ table.map Prod.fst, (a, j.ledger.code a) ∈ table := by
    intro a mem
    obtain ⟨⟨addr, code⟩, pair, eq⟩ := List.mem_map.mp mem
    cases eq
    simpa only [installed _ pair] using pair
  apply Network.of_catalog checked
  intro k g node
  induction node with
  | root => exact member _ root
  | @enter k g p t before reached move ih =>
    apply member
    refine target ?_ reached move
    rw [before.images]
    exact List.all_eq_true.mp addresses _ ih

theorem total (cert : closed table = true) (installed : Installed table j)
    (root : f.codeAt ∈ table.map Prod.fst) : ∃ a, run j f = some a :=
  network_total (network cert installed root)

end FormalEVM.World.Execution.Coverage.Direct

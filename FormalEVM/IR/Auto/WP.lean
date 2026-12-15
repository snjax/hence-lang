import FormalEVM.IR.WordReturn
import FormalEVM.IR.Checked.Stack

/-! A proof-producing symbolic executor for bytecode. Untrusted search picks a
tree of cut points and bounds on straight-line reduction. Ordinary instructions
use Storage.step itself. A bad instruction, a truncated path or a stack fault
cannot discharge a continuation. -/
namespace FormalEVM.IR.Auto.WP
open EVM
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

abbrev Post := Bool → Bytes → Storage.State → Prop
abbrev Goal := Frame → Storage.State → Prop

variable {c : Bytes} {i : Input} {e : Storage.Env} {o f : Frame}
  {s t : Storage.State} {cap : Nat} {Q : Post} {K : Goal}

def Proves (c : Bytes) (i : Input) (e : Storage.Env) (o : Frame) (s : Storage.State)
    (Q : Post) (K : Goal) :=
  ∀ {cap f t}, ReachedFrom o c i e s cap f t → K f t →
    ∃ b r d u, Q r d u ∧ FinishedFrom o c i e s b r d u

/-- Evaluation stops *before* the next branch. The length is a hint, independent
of the amount of gas supplied to the real call. -/
def block (c : Bytes) (i : Input) (e : Storage.Env) (K : Goal) : Nat → Goal
  | 0, f, t => K f t
  | n+1, f, t =>
    match Storage.step c i e f t with
    | .next g _ b u => (0 < g ∧ b.stack.length ≤ 1024) ∧ block c i e K n b u
    | _ => False

theorem Proves.block (k : Proves c i e o s Q K) (n : Nat) :
    Proves c i e o s Q (WP.block c i e K n) := by
  induction n with
  | zero => exact k
  | succ n ih =>
    intro cap f t p h
    rw [WP.block] at h
    split at h <;> try contradiction
    next g guard b u step =>
      have path := Storage.Path.cons step h.1 (.refl b u)
      exact ih (p.trans path (Nat.le_refl _)) h.2

def goto (c : Bytes) (K : Goal) : Goal
  | ⟨pc,d::xs,mem⟩, t =>
    (c[pc]?.getD 0).toNat = 0x56 ∧ d ∈ jumpdests c ∧ xs.length ≤ 1024 ∧ K ⟨d,xs,mem⟩ t
  | _, _ => False

theorem Proves.goto (k : Proves c i e o s Q K) : Proves c i e o s Q (WP.goto c K) := by
  rintro cap ⟨pc,_|⟨d,xs⟩,mem⟩ t p h
  · exact False.elim h
  obtain ⟨op,dst,room,good⟩ := h
  exact k (p.fixed (Storage.Path.ofPure (Checked.jump room op dst))) good

def fork (c : Bytes) (no yes : Goal) : Goal
  | ⟨pc,d::x::xs,mem⟩, t =>
    (c[pc]?.getD 0).toNat = 0x57 ∧ d ∈ jumpdests c ∧ xs.length ≤ 1024 ∧
    (x = 0 → no ⟨pc+1,xs,mem⟩ t) ∧ (x ≠ 0 → yes ⟨d,xs,mem⟩ t)
  | _, _ => False

theorem Proves.fork {yes : Goal} (k : Proves c i e o s Q K) (j : Proves c i e o s Q yes) :
    Proves c i e o s Q (WP.fork c K yes) := by
  rintro cap ⟨pc,_|⟨d,_|⟨x,xs⟩⟩,mem⟩ t p h
  · exact False.elim h
  · exact False.elim h
  obtain ⟨op,dst,room,zero,nonzero⟩ := h
  have path := p.fixed (Storage.Path.ofPure (.cons
    (Proof.Steps.conditional op dst) (by simp [room]) (.refl _)))
  by_cases eq : x = 0
  · rw [ite_eq_left eq] at path
    exact k path (zero eq)
  rw [ite_eq_right eq] at path
  exact j path (nonzero eq)

def answer (c : Bytes) (Q : Post) : Goal
  | ⟨pc,[x],[]⟩, t => wordReturn c pc = true ∧ Q false (write 32 x) t
  | _, _ => False

theorem answered : Proves c i e o s Q (answer c Q) := by
  intro cap f t p h
  unfold answer at h
  split at h <;> try contradiction
  exact ⟨_,_,_,_,h.2,p.reply (len:=0) (fee:=6) (tail:=[]) h.1 rfl rfl
    (by simp [put,slice]) (Nat.le_refl _)⟩

/-- MSIZE replaces PUSH1 32 only when the return word occupies all memory. -/
def shortReply (c : Bytes) (pc : Nat) :=
  Region.sees c pc [.op 95,.op 82,.op 89,.op 95,.op 243]

theorem shortSteps {pc : Nat} (x : Nat) (ok : shortReply c pc = true) :
    (c[pc]?.getD 0).toNat = 95 ∧ (c[pc+1]?.getD 0).toNat = 82 ∧
    (c[pc+4]?.getD 0).toNat = 243 ∧
    Path c i ⟨pc+2,[],write 32 x⟩ 4 ⟨pc+4,[0,32],write 32 x⟩ := by
  simp only [shortReply,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨a,b,d,f0,g,_⟩ := ok
  refine ⟨a,b,g,?_⟩
  refine Path.first (g := 2) (b := ⟨pc+3,[32],write 32 x⟩) ?_ (by simp) ?_
  · simp only [EVM.step,d]
    simp [words]
  refine .cons (g := 2) ?_ (by simp) (.refl _)
  simp only [EVM.step,f0]

theorem answeredShort {x pc : Nat}
    (p : ReachedFrom o c i e s cap ⟨pc,[x],[]⟩ t) (ok : shortReply c pc = true) :
    FinishedFrom o c i e s (cap+12) false (write 32 x) t := by
  obtain ⟨a,b,g,last⟩ := shortSteps (i := i) x ok
  have start : Path c i ⟨pc,[x],[]⟩ 2 ⟨pc+1,[0,x],[]⟩ :=
    .cons (g := 2) (by simp only [step,a]) (by simp) (.refl _)
  have store : Storage.Plain c i e ⟨pc+1,[0,x],[]⟩ t 6 ⟨pc+2,[],write 32 x⟩ t :=
    Storage.one (Storage.mstore b (n := 0) rfl rfl (by simp [put,slice])) (by simp)
  have halt : step c i ⟨pc+4,[0,32],write 32 x⟩ = .halt 0 false (write 32 x) := by
    simp only [step,g]
    change Action.halt (expand (write 32 x) 0 32) false (write 32 x) = _
    simp [expand,memCost,words]
  exact (((p.fixed (Storage.Path.ofPure start)).fixed store).fixed
    (Storage.Path.ofPure last)).halt (Storage.step_halt halt) (by omega)

def deny (c : Bytes) (s : Storage.State) (Q : Post) : Goal :=
  fun f _ => Region.reject c f.pc = true ∧ f.stack.length ≤ 1022 ∧ Q true [] s

theorem denied : Proves c i e o s Q (deny c s Q) := by
  rintro cap ⟨pc,xs,mem⟩ t p ⟨ok,lim,post⟩
  exact ⟨_,_,_,_,post,p.abort ok lim (Nat.le_refl _)⟩

/-- General terminal, including nonzero memory fees and rollback. -/
def finish (c : Bytes) (i : Input) (e : Storage.Env) (s : Storage.State) (Q : Post) : Goal :=
  fun f t => match Storage.step c i e f t with
    | .halt _ r d => Q r d (if r then s else t)
    | _ => False

theorem finished : Proves c i e o s Q (finish c i e s Q) := by
  intro cap f t p h
  simp only [finish] at h
  split at h <;> try contradiction
  next g r d step =>
    obtain ⟨cost,need,path,_⟩ := p
    refine ⟨_,_,_,_,h,cost+g,max need (cost+g),Nat.le_max_right _ _,Nat.le_refl _,?_⟩
    intro gas
    exact path.terminal step (Nat.lt_succ_self _)

end FormalEVM.IR.Auto.WP

import FormalEVM.World.WriteProgress
import FormalEVM.World.Reentry
import FormalEVM.World.WriteStep

/-! A finite over-approximation of all persistent writes by an installed
    program, stable under arbitrary supported foreign execution. The proof
    follows the whole call tree, including re-entry and child rollback. -/
namespace FormalEVM.World.Execution.WriteSet
open Calls EVM.TailCheck
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

structure Plan where
  slots : List Nat
  cuts : List Nat
  fuel : Nat

def destination (slots : List Nat) (xs : Stack) : Bool :=
  match xs with
  | some key :: _ => slots.contains key
  | _ => false

/-- No delegation from the checked program. At a back edge or a join,
    forget all known stack words and re-check the target separately. -/
def check (code : Bytes) (plan : Plan) : Nat → Nat → Stack → Bool
  | 0, _, _ => false
  | fuel+1, pc, xs =>
    let op := (code[pc]?.getD 0).toNat
    let k := fun next ys => plan.cuts.contains next || check code plan fuel next ys
    (op != 0xf4) && (op != 0x55 || destination plan.slots xs) &&
      (if op = 0x56 ∧ (xs.head?.join).isNone then
         (EVM.jumpdests code).all plan.cuts.contains
       else if op = 0x36 ∨ op = 0x5c then k (pc+1) [] else accepts code (2^256+32) pc xs k)

def valid (code : Bytes) (plan : Plan) :=
  (0 :: plan.cuts).all fun pc => check code plan plan.fuel pc []

variable {code : Bytes} {plan : Plan} {p q : Process} {pool : Address}
  {j : State} {f : Frame} {key : Nat} {a : Outcome}

def Ready (code : Bytes) (plan : Plan) (p : Process) :=
  image p = code ∧ ∃ n xs, check code plan n p.cpu.pc xs = true ∧ Fits xs p.cpu.stack

private theorem initial (ok : valid code plan = true) (installed : j.ledger.code f.codeAt = code) :
    Ready code plan (start j f) :=
  ⟨installed,plan.fuel,[],List.all_eq_true.mp ok 0 (by simp),by simp [Fits]⟩

/-- Dynamic JUMP in a table dispatcher. Every legal destination starts
    a separately checked segment without assumptions on the stack. -/
private theorem indirect {k : Nat → Stack → Bool}
    (op : ((image p)[p.cpu.pc]?.getD 0).toNat = 0x56)
    (all : ∀ d ∈ EVM.jumpdests (image p), k d [] = true) : Tail.After p k (step p) := by
  rw [step,EVM.Storage.step,EVM.step]
  dsimp only
  rw [op]
  cases p.cpu.stack with
  | nil => exact True.intro
  | cons dest rest =>
    by_cases valid : dest ∈ EVM.jumpdests (image p)
    · simp only [valid,↓reduceIte]
      unfold advance
      split
      · trivial
      exact ⟨rfl,[],all dest valid,by simp [Fits]⟩
    simp only [valid,↓reduceIte]
    exact True.intro

private theorem progress (ok : valid code plan = true) (ready : Ready code plan p)
    (outside : key ∉ plan.slots) :
    ((image p)[p.cpu.pc]?.getD 0 ≠ (0xf4 : UInt8)) ∧
    ((image p)[p.cpu.pc]?.getD 0 = (0x55 : UInt8) → ∀ ys, p.cpu.stack ≠ key :: ys) ∧
    ∀ k : Process, image k = image p →
      (step p = .next k ∨ ∃ t b, step p = .enter t ∧ k = resume t b) → Ready code plan k := by
  obtain ⟨same,(_|fuel),xs,h,fit⟩ := ready
  · contradiction
  subst code
  rw [check] at h
  obtain ⟨⟨del,write⟩,branch⟩ := Bool.and_eq_true_iff.mp h |>.imp_left Bool.and_eq_true_iff.mp
  refine ⟨fun d => ?_,fun store ys eq => ?_,?_⟩
  · rw [d] at del
    contradiction
  · rw [store] at write
    change (false || destination plan.slots xs) = true at write
    simp only [Bool.false_or,destination] at write
    split at write <;> try contradiction
    rename_i x rest
    have top := fit 0 x rfl
    simp only [eq,List.getElem?_cons_zero,Option.some.injEq] at top
    exact outside (top.symm ▸ (List.contains_iff_mem.mp write : x ∈ plan.slots))
  let cont := fun next ys => plan.cuts.contains next || check (image p) plan fuel next ys
  have after : Tail.After p cont (step p) := by
    split at branch
    · rename_i jump
      apply indirect jump.1
      intro d mem
      exact Bool.or_eq_true_iff.mpr (.inl (List.all_eq_true.mp branch d mem))
    split at branch
    · exact special (by assumption) branch
    · exact Tail.progress branch fit
  intro r same path
  have good : Tail.Ready p cont r := by
    rcases path with move | ⟨t,b,move,rfl⟩
    · rw [move] at after
      exact after
    · rw [move] at after
      exact after b
  obtain ⟨_,ys,pass,fits⟩ := good
  refine ⟨same,?_⟩
  rcases Bool.or_eq_true_iff.mp pass with cut | checked
  · exact ⟨plan.fuel,[],List.all_eq_true.mp ok _ (List.mem_cons_of_mem _ (List.contains_iff_mem.mp cut)),
      by simp [Fits]⟩
  exact ⟨fuel,ys,checked,fits⟩

private theorem keeps (ok : valid code plan = true) (outside : key ∉ plan.slots)
    (installed : p.journal.ledger.code pool = code)
    (ready : p.env.owner = pool → Ready code plan p)
    (saved : p.journal.ledger.state.current pool key = j.ledger.state.current pool key)
    (ran : eval j p = some a) :
    a.pending.ledger.state.current pool key = j.ledger.state.current pool key := by
  induction gas : p.env.gas using Nat.strongRecOn generalizing p j a with
  | ind gas ih =>
    cases move : step p with
    | unsupported => rw [eval,drive,move] at ran; contradiction
    | halt exit left =>
      rw [eval,drive,move] at ran
      cases ran
      simp only [close]
      split <;> first | exact saved | rfl
    | next q =>
      rw [eval_next move] at ran
      have facts := Gate.localStep move
      refine ih _ (gas ▸ next_lt move) ((congrFun (next_code move) pool).trans installed) ?_ ?_ ran rfl
      · intro here
        exact (progress ok (ready (facts.owner ▸ here)) outside).2.2 q
          (next_image move) (.inl move)
      · refine Eq.trans ?_ saved
        by_cases here : p.env.owner = pool
        · rw [← here]
          exact current move (progress ok (ready here) outside).2.1
        exact congrFun (facts.foreign pool (Ne.symm here)).persistent key
    | enter t =>
      have called := entered_step move
      have facts := entered called
      rw [eval_enter called] at ran
      cases child : run t.entry t.child with
      | none => rw [child] at ran; contradiction
      | some b =>
        rw [child] at ran
        have begin : t.entry.ledger.code pool = code := by rw [child_code move,installed]
        have execute : eval t.entry (start t.entry t.child) = some b := by
          unfold run at child
          split at child <;> first | contradiction | exact child
        have result : b.pending.ledger.state.current pool key =
            t.entry.ledger.state.current pool key := by
          refine ih t.child.gas (gas ▸ child_gas called) begin ?_ rfl execute rfl
          intro here
          change t.child.owner = pool at here
          have whereAt : t.child.codeAt = pool := by
            by_cases owner : p.env.owner = pool
            · exact route move (progress ok (ready owner) outside).1 owner here
            exact Gate.route facts.dispatch owner here
          exact initial ok (by rw [whereAt,begin])
        have less := decrease called (a := b) (metered child)
        have back : (resume t b).journal.ledger.code pool = code := by
          rw [resume_code move child,installed]
        refine ih _ (gas ▸ less) back ?_ ?_ ran rfl
        · intro here
          have owner : (resume t b).env.owner = p.env.owner := facts.owner
          exact (progress ok (ready (owner ▸ here)) outside).2.2 _ (resume_image move child)
            (.inr ⟨t,b,move,rfl⟩)
        · refine Eq.trans ?_ saved
          change (b.finish t.suspended.journal).ledger.state.current pool key = _
          unfold Attempt.finish
          split
          · exact result.trans (congrFun
              (Gate.entry_frozen facts (Gate.Intact.refl pool _).toFrozen).persistent key)
          rw [facts.touch]
          rfl

/-- Arbitrary caller, foreign code, transaction-local storage and gas.
    A delegate frame at the root must use the certified code if its owner
    is the protected account. Descendant routing is derived from execution. -/
theorem preserves (ok : valid code plan = true)
    (installed : j.ledger.code pool = code)
    (entry : f.owner = pool → f.codeAt = pool)
    (ran : run j f = some a) :
    ∀ key ∉ plan.slots, a.pending.ledger.state.current pool key = j.ledger.state.current pool key := by
  intro key outside
  refine keeps (p := start j f) ok outside installed (fun owner =>
    initial ok (by rw [entry owner,installed])) rfl ?_
  unfold run at ran
  split at ran <;> first | contradiction | exact ran

/-- A public guarantee on execution, independent of the checking algorithm. -/
def Confined (runtime : Bytes) (slots : List Nat) : Prop :=
  ∀ {j : State} {pool : Address} {f : Frame} {a : Outcome},
    j.ledger.code pool = runtime → (f.owner = pool → f.codeAt = pool) →
    run j f = some a → ∀ key ∉ slots,
      a.pending.ledger.state.current pool key = j.ledger.state.current pool key

theorem sound (ok : valid code plan = true) : Confined code plan.slots :=
  fun installed entry ran => preserves ok installed entry ran

/-- The frame property also holds *during* execution. This includes every
    call site and subcall, even when its parent has no successful outcome. -/
def PrefixConfined (runtime : Bytes) (slots : List Nat) : Prop :=
  ∀ {j : State} {pool : Address} {f : Frame} {k : State} {g : Frame} {p : Process},
    j.ledger.code pool = runtime → (f.owner = pool → f.codeAt = pool) →
    Coverage.Descendant j f k g → Coverage.Reached (start k g) p →
    ∀ key ∉ slots, p.journal.ledger.state.current pool key = j.ledger.state.current pool key

private theorem childEntry {t : Call} (ok : valid code plan = true) (outside : key ∉ plan.slots)
    (ready : p.env.owner = pool → Ready code plan p) (move : step p = .enter t)
    (here : t.child.owner = pool) : t.child.codeAt = pool := by
  by_cases owner : p.env.owner = pool
  · exact route move (progress ok (ready owner) outside).1 owner here
  exact Gate.route (entered (entered_step move)).dispatch owner here

private theorem prefixState (ok : valid code plan = true) (outside : key ∉ plan.slots)
    (installed : j.ledger.code pool = code) (entry : f.owner = pool → f.codeAt = pool)
    (path : Coverage.Reached (start j f) p) :
    p.journal.ledger.state.current pool key = j.ledger.state.current pool key ∧
    (p.env.owner = pool → Ready code plan p) := by
  induction path with
  | start => exact ⟨rfl, fun h => initial ok (by rw [entry h, installed])⟩
  | @next p q _ move ih =>
    have facts := Gate.localStep move
    constructor
    · refine Eq.trans ?_ ih.1
      by_cases here : p.env.owner = pool
      · rw [← here]
        exact current move (progress ok (ih.2 here) outside).2.1
      exact congrFun (facts.foreign pool (Ne.symm here)).persistent key
    · intro here
      exact (progress ok (ih.2 (facts.owner ▸ here)) outside).2.2 q (next_image move) (.inl move)
  | @returned p t b reached move child ih =>
    have facts := entered (entered_step move)
    have result := preserves ok (pool:=pool) (by rw [child_code move,reached.images]; exact installed)
      (childEntry ok outside ih.2 move) child key outside
    constructor
    · refine Eq.trans ?_ ih.1
      change (b.finish t.suspended.journal).ledger.state.current pool key = _
      unfold Attempt.finish
      split
      · exact result.trans (congrFun (Gate.entry_frozen facts (Gate.Intact.refl pool _).toFrozen).persistent key)
      rw [facts.touch]
      rfl
    · intro here
      have owner : (resume t b).env.owner = p.env.owner := facts.owner
      exact (progress ok (ih.2 (owner ▸ here)) outside).2.2 _ (resume_image move child)
        (.inr ⟨t,b,move,rfl⟩)

theorem prefixSound (ok : valid code plan = true) : PrefixConfined code plan.slots := by
  intro j pool f k g p installed entry node path key outside
  suffices pair : k.ledger.state.current pool key = j.ledger.state.current pool key ∧
      (g.owner = pool → g.codeAt = pool) from
    (prefixState ok outside (by rw [node.images]; exact installed) pair.2 path).1.trans pair.1
  clear path
  induction node with
  | root => exact ⟨rfl,entry⟩
  | @enter k g p t parent reached move ih =>
    have inv := prefixState ok outside (pool:=pool) (by rw [parent.images]; exact installed) ih.2 reached
    have facts := entered (entered_step move)
    exact ⟨(congrFun (Gate.entry_frozen facts (Gate.Intact.refl pool _).toFrozen).persistent key).trans
      (inv.1.trans ih.1), childEntry ok outside inv.2 move⟩

end FormalEVM.World.Execution.WriteSet

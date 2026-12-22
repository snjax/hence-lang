import Std.Data.TreeSet.Lemmas
import Hence.World.TailBody

/-! Calldata suffixes in shared subroutines and loops. A return PC can live
below several unknown operands, so a node includes the abstract stack.
The search only proposes a table. Validation checks its root and closure
against the installed instruction stream, independently of the search. -/
namespace Hence.World.Execution.Tail.Graph
open Calls EVM.TailCheck

attribute [local instance] lexOrd
abbrev Point := Nat × Stack
abbrev Table := Std.TreeSet Point

/-- A recognized sequence on nonempty input returns a PC and the literal
    words it pushes above the existing stack, in top-first order. -/
abbrev Shortcut := EVM.Bytes → Nat → Option (Nat × List Nat)

private def successor (dest : Nat × List Nat) (xs : Stack) : Point :=
  (dest.1,dest.2.map some ++ xs)

private theorem pushed {xs : Stack} {ys : List Nat} (fit : Fits xs ys) (words : List Nat) :
    Fits (words.map some ++ xs) (words ++ ys) := by
  induction words with
  | nil => exact fit
  | cons _ _ ih =>
    rintro (_|i) n eq
    · simpa using eq
    exact ih i n eq

def Sound (jump : Shortcut) : Prop :=
  ∀ (j : State) (bs : EVM.Bytes) {p : Process} {dest : Nat × List Nat},
    jump (image p) p.cpu.pc = some dest → 0 < p.env.data.length →
    (∀ q : Process, image q = image p → q.env.gas < p.env.gas → q.env.data = p.env.data →
      q.cpu.pc = dest.1 → q.cpu.stack = dest.2 ++ p.cpu.stack → eval j q = eval j (append q bs)) →
    eval j p = eval j (append p bs)

def plain : Shortcut := fun _ _ => none

theorem plain_sound : Sound plain := by
  intro _ _ _ _ h
  contradiction

private def collect (jump : Shortcut) (code : EVM.Bytes) (size : Nat) :
    Nat → Table → List Point → Table
  | _, seen, [] => seen
  | 0, _, _ => {}
  | fuel+1, seen, pt :: todo =>
    if seen.contains pt then collect jump code size fuel seen todo
    else if pt.2.length > 96 then {}
    else
      let more := match jump code pt.1 with
        | some dest => [successor dest pt.2]
        | none => successors (fun _ => []) (fun xs ys => xs ++ ys ()) code size pt.1
            (code[pt.1]?.getD 0).toNat pt.2 (fun pc xs => [(pc,xs)])
      collect jump code size fuel (seen.insert pt) (more ++ todo)

private def closedAt (jump : Shortcut) (code : EVM.Bytes) (size : Nat) (states : Table)
    (pc : Nat) (xs : Stack) : Bool :=
  match jump code pc with
  | some dest => decide (0 < size) && states.contains (successor dest xs)
  | none => accepts code size pc xs (fun n ys => states.contains (n,ys))

def validate (jump : Shortcut) (code : EVM.Bytes) (size pc : Nat) (states : Table) : Bool :=
  states.contains (pc,[]) && states.toList.all fun (i,xs) => closedAt jump code size states i xs

def check (jump : Shortcut) (code : EVM.Bytes) (size pc : Nat) : Bool :=
  validate jump code size pc (collect jump code size 32768 {} [(pc,[])])

variable {jump : Shortcut} {code : EVM.Bytes} {size pc : Nat}

/-- Inductive cutpoints and immediate control-flow edges share the same
    semantic argument. A witness must justify every step, including both
    destinations of a conditional and the resumption of an external call. -/
theorem closed (sound : Sound jump) (good : Nat → Stack → Prop)
    (root : good pc [])
    (stepOK : ∀ pc xs, good pc xs →
      (∃ dest, jump code pc = some dest ∧ 0 < size ∧ good dest.1 (dest.2.map some ++ xs)) ∨
      ∃ k, accepts code size pc xs k = true ∧ ∀ n ys, k n ys = true → good n ys) :
    Body code size pc := by
  intro p img entry full j bs
  have go (p : Process) (img : image p = code) (full : size ≤ p.env.data.length)
      (xs : Stack) (mem : good p.cpu.pc xs) (fit : Fits xs p.cpu.stack) :
      eval j p = eval j (append p bs) := by
    induction gas : p.env.gas using Nat.strongRecOn generalizing p xs with
    | ind gas ih =>
      rcases stepOK _ _ mem with ⟨dest,found,positive,pass⟩ | ⟨k,row,contOK⟩
      · rw [← img] at found
        apply sound j bs found (Nat.lt_of_lt_of_le positive full)
        intro q same less input target stack
        rw [gas] at less
        rw [← target] at pass
        exact ih _ less q (same.trans img) (input.symm ▸ full) _
          pass (stack.symm ▸ pushed fit dest.2) rfl
      · rw [← img] at row
        obtain ⟨len,copy,bound⟩ := safeBranch (f := p.cpu) row fit
        have result := progress row fit
        have cont (q : Process) (same : image q = image p) (less : q.env.gas < p.env.gas)
            (ready : Ready p k q) : eval j q = eval j (append q bs) := by
          obtain ⟨input,ys,pass,fits⟩ := ready
          rw [gas] at less
          exact ih _ less q (same.trans img) (input.symm ▸ full) ys (contOK _ _ pass) fits rfl
        apply transport j (step_append p bs len copy (fun x ys o s => Nat.le_trans (bound x ys o s) full))
        · intro q move
          rw [move] at result
          exact cont q (next_image move) (next_lt move) result
        · intro t move a ran
          rw [move] at result
          exact cont _ (resume_image move ran) (decrease (entered_step move) (a := a) (metered ran)) (result a)
  rw [← entry] at root
  exact go p img full [] root (by simp [Fits])

theorem validated {states : Table} (sound : Sound jump)
    (ok : validate jump code size pc states = true) : Body code size pc := by
  obtain ⟨root,all⟩ := Bool.and_eq_true_iff.mp ok
  apply closed sound (fun n ys => states.contains (n,ys) = true) root
  intro i xs mem
  have row : closedAt jump code size states i xs = true :=
    List.all_eq_true.mp all _ (Std.TreeSet.mem_toList.mpr (Std.TreeSet.contains_iff_mem.mp mem))
  unfold closedAt at row
  split at row
  · rename_i dest found
    obtain ⟨positive,pass⟩ := Bool.and_eq_true_iff.mp row
    exact .inl ⟨dest, found, of_decide_eq_true positive, pass⟩
  exact .inr ⟨_,row,fun _ _ pass => pass⟩

/-- A proposed block table. It is always checked against the full image. -/
def labels (jump : Shortcut) (code : EVM.Bytes) (size pc : Nat) : List Point :=
  (collect jump code size 32768 {} [(pc,[])]).toList.filter fun (k,xs) =>
    k == pc && xs.isEmpty || code[k]?.getD 0 == 0x5b

theorem checked (sound : Sound jump) (ok : check jump code size pc = true) : Body code size pc :=
  validated sound ok

def all (jump : Shortcut) (code : EVM.Bytes) (sites : List (Nat × Nat)) : Bool :=
  sites.all fun (n,i) => check jump code n i

theorem bodies {sites : List (Nat × Nat)} (sound : Sound jump)
    (ok : all jump code sites = true) : ∀ row ∈ sites, Body code row.1 row.2 :=
  fun _ mem => checked sound (List.all_eq_true.mp ok _ mem)

end Hence.World.Execution.Tail.Graph

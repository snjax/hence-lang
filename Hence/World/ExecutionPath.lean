import Hence.World.Execution

namespace Hence.World.Execution
open Calls

variable {entry j : State} {p q r : Process} {a : Outcome} {t : Call}
  {cost need : Nat} {b : EVM.Frame} {s : EVM.Storage.State}

section
variable [H : EVM.Hash]

theorem drive_more {n m : Nat} (h : drive entry n p = some a) (bound : n ≤ m) :
    drive entry m p = some a := by
  induction n generalizing p entry m a with
  | zero => contradiction
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [drive] at h ⊢
      cases act : step p <;> rw [act] at h <;> simp only at h ⊢
      case next => exact ih h (by omega)
      case halt => exact h
      case unsupported => contradiction
      case enter t =>
        split at h
        · contradiction
        next native =>
          rw [ite_eq_right native]
          cases child : drive t.entry n (start t.entry t.child)
          · rw [child] at h; contradiction
          · rw [child] at h
            rw [ih child (Nat.le_of_succ_le_succ bound)]
            exact ih h (by omega)

def eval (entry : State) (p : Process) := drive entry (p.env.gas + 1) p

/-- A continuation theorem. The original frame checkpoint is unchanged, even if
    several paths and successful subcalls precede an eventual rollback. -/
def Path (p q : Process) : Prop := ∀ entry a, eval entry q = some a → eval entry p = some a

theorem Path.refl (p : Process) : Path p p := fun _ _ h => h

theorem Path.trans (h : Path p q) (k : Path q r) : Path p r :=
  fun j a e => h j a (k j a e)

theorem Path.one (h : step p = .next q) (less : q.env.gas < p.env.gas) : Path p q := by
  intro j a tail
  unfold eval at *
  rw [drive, h]
  exact drive_more tail less

theorem halt {e : Exit} {left : Nat} (h : step p = .halt e left) (j : State) :
    eval j p = some (close j p e left) := by rw [eval,drive,h]

theorem run_of_path {f : Frame} (native : precompile f.codeAt = false)
    (h : Path (start j f) p) (tail : eval j p = some a) : run j f = some a := by
  unfold run
  rw [native]
  exact h _ _ tail

end

@[simp] theorem project_patch (j : State) (owner : Address) (s : EVM.Storage.State) :
    project (patch j owner s) owner = s := by simp [project,patch]

private theorem select_owner {α : Type} (f : Address → α) (owner : Address) :
    (fun x => if x = owner then f owner else f x) = f := by
  funext x; split <;> simp_all

@[simp] theorem patch_project (j : State) (owner : Address) :
    patch j owner (project j owner) = j := by simp [patch,project,select_owner]

private theorem select_last {α : Type} (f : Address → α) (owner : Address) (a b : α) :
    (fun x => if x = owner then b else if x = owner then a else f x) =
    (fun x => if x = owner then b else f x) := by
  funext x; split <;> simp_all

@[simp] theorem patch_patch (j : State) (owner : Address) (s t : EVM.Storage.State) :
    patch (patch j owner s) owner t = patch j owner t := by simp [patch,select_last]

def applyStorage (p : Process) (cost : Nat) (b : EVM.Frame) (s : EVM.Storage.State) : Process :=
  {p with
    cpu := b, env := {p.env with gas := p.env.gas-cost},
    journal := patch p.journal p.env.owner s}

@[simp] theorem applyStorage_join (p : Process) (g h : Nat) (a b : EVM.Frame)
    (s t : EVM.Storage.State) :
    applyStorage (applyStorage p g a s) h b t = applyStorage p (g+h) b t := by
  simp [applyStorage,Nat.sub_sub]

variable [H : EVM.Hash]

private theorem storageAux {code i e cpu state}
    (path : EVM.Storage.Path code i e cpu state cost need b s) (p : Process)
    (initCode : image p = code) (input : Pure.input p.env = i)
    (ctx : context p.journal p.env = e) (fr : p.cpu = cpu)
    (st : project p.journal p.env.owner = state) :
    (need ≤ p.env.gas → Path p (applyStorage p cost b s)) ∧
    (p.env.gas < need → ∀ entry, eval entry p = some ⟨entry,.exception,0,p.observations⟩) := by
  induction path generalizing p with
  | refl =>
    rw [←fr, ←st]
    simp [applyStorage, Path.refl]
  | @cons a b c st₀ t u g guard paid required h bounds _ ih =>
    have act : step p = advance p g guard b (patch p.journal p.env.owner t) := by
      rw [step,initCode,input,ctx,fr,st,h]
    by_cases insuff : p.env.gas < g ∨ p.env.gas < guard ∨ b.stack.length > 1024
    · rw [advance,ite_eq_left insuff] at act
      exact ⟨fun _ => by omega, fun _ entry => halt act entry⟩
    · let q := applyStorage p g b t
      have first : Path p q := Path.one (by rw [act,advance,ite_eq_right insuff]; rfl)
        (by change p.env.gas - g < p.env.gas; omega)
      have tail := ih q initCode input ctx rfl (project_patch _ _ _)
      constructor
      · intro enough
        have cont := tail.1 (by change required ≤ p.env.gas - g; omega)
        simpa only [q,applyStorage_join] using first.trans cont
      · intro short entry
        exact first entry _ (tail.2 (by change p.env.gas - g < required; omega) entry)

theorem Path.storage (path : EVM.Storage.Path (image p) (Pure.input p.env)
    (context p.journal p.env) p.cpu (project p.journal p.env.owner) cost need b s)
    (enough : need ≤ p.env.gas) : Path p (applyStorage p cost b s) :=
  (storageAux path p rfl rfl rfl rfl rfl).1 enough

theorem storage_short (path : EVM.Storage.Path (image p) (Pure.input p.env)
    (context p.journal p.env) p.cpu (project p.journal p.env.owner) cost need b s)
    (short : p.env.gas < need) (entry : State) :
    eval entry p = some ⟨entry,.exception,0,p.observations⟩ :=
  (storageAux path p rfl rfl rfl rfl rfl).2 short entry

end Hence.World.Execution

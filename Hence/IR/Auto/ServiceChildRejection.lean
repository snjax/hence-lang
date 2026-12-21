import Hence.IR.Auto.ServiceLocalRefusal

/-! All recognized post-call branches reject a zero status, including
    a nonempty REVERT. Word and boolean branches also inspect the length.
    Attribute the response to the entered ticket, retaining its subtree. -/
namespace Hence.IR.Auto.ServiceLocalRefusal
open World World.Execution
attribute [local irreducible] step run eval

variable {code : Bytes} {reject : Nat} {j : State} {f : Frame} {p : Process}
  {t : Call} {a : Outcome}

/-- A caller copying at least one complete word to offset zero can
    check the response directly, without inspecting any local memory. -/
theorem Handler.notTrue (offset : t.msg.outOffset = 0) (width : 32 ≤ t.msg.outSize)
    (bad : EVM.read 32 (Calls.data a.exit) ≠ 1) :
    Handler.boolean.rejects (resume t a) a.exit = true := by
  by_cases short : (Calls.data a.exit).length < 32
  · simp [Handler.rejects,short]
  have copied : EVM.read 32 (resume t a).cpu.memory = EVM.read 32 (Calls.data a.exit) := by
    simp only [resume,Calls.finishCall,offset]
    exact Transfer.copiedWord _ _ width (Nat.le_of_not_lt short)
  simp [Handler.rejects,copied,bad]

def RejectedChild (j : State) (f : Frame) (p : Process) (t : Call) (a : Outcome)
    (kind : Handler) (o : Outcome) : Prop :=
  run j f = some o ∧ o.exit.success = false ∧
  Gate.rejected j (resume t a) (kind.cost (resume t a)) = some o ∧
  o.observed = p.observations ++ (⟨t.msg.kind,t.child,a.exit,a.gasLeft⟩ :: a.observed)

/-- No hypothesis about the parent result, the number of earlier calls,
    the rest of the code, the child's return bytes or its internal calls. -/
theorem Covers.returned (all : Covers code reject) (gate : Gate.Installed code reject)
    (img : j.ledger.code f.codeAt = code) (native : Calls.precompile f.codeAt = false)
    (path : Coverage.Reached (start j f) p)
    (move : step p = .enter t) (ran : run t.entry t.child = some a) :
    ∃ kind, handler code reject p.cpu.pc = some kind ∧
      (kind.rejects (resume t a) a.exit = true → ∃ o, RejectedChild j f p t a kind o) := by
  obtain ⟨allowed,site⟩ := all img path
  obtain ⟨tag,atPC,stack,room⟩ := StackLimit.returned path move a
  obtain ⟨kind,found,_⟩ := site (by rcases tag with x | x | x; exact .inl x; contradiction; exact .inr x)
  refine ⟨kind,found,?_⟩
  intro bad
  have reached := path.returned move ran
  have imageAfter : image (resume t a) = code := reached.same.trans img
  rw [← imageAfter] at gate found
  have denied := (reached.eval_eq j).trans (rejects gate atPC found stack rfl (by omega) bad j)
  have obs : (resume t a).observations =
      p.observations ++ (⟨t.msg.kind,t.child,a.exit,a.gasLeft⟩ :: a.observed) := by
    simp only [resume,Calls.finishCall,(Calls.entered (entered_step move)).history]
  unfold RejectedChild
  unfold Gate.rejected at denied ⊢
  split at denied <;> exact ⟨_,run_of_path native (.refl _) denied,rfl,
    by split <;> first | rfl | contradiction,obs⟩

theorem Covers.failedChild (all : Covers code reject) (gate : Gate.Installed code reject)
    (img : j.ledger.code f.codeAt = code) (native : Calls.precompile f.codeAt = false)
    (path : Coverage.Reached (start j f) p)
    (move : step p = .enter t) (ran : run t.entry t.child = some a) (failed : a.exit.success = false) :
    ∃ kind o, handler code reject p.cpu.pc = some kind ∧ RejectedChild j f p t a kind o := by
  obtain ⟨kind,found,settle⟩ := all.returned gate img native path move ran
  obtain ⟨o,post⟩ := settle (kind.failed _ failed)
  exact ⟨kind,o,found,post⟩

/-- Search for a rejected direct child. A successful result identifies
    both the call site and the complete child receipt. -/
def childEdge (reject : Nat) : FrameSearch.Edge → Option (Nat × Nat × Observation)
  | .halted .. | .localStep .. => none
  | .returned p t a => do
      let kind ← handler (image p) reject p.cpu.pc
      let q := resume t a
      guard (kind.rejects q a.exit)
      return (p.cpu.pc,kind.cost q,⟨t.msg.kind,t.child,a.exit,a.gasLeft⟩)

def childProbe (reject fuel : Nat) (j : State) (f : Frame) :=
  FrameSearch.find (childEdge reject) fuel (start j f)

theorem Covers.childProbe_sound {pc cost fuel : Nat} {v : Observation}
    (all : Covers code reject) (gate : Gate.Installed code reject)
    (img : j.ledger.code f.codeAt = code) (native : Calls.precompile f.codeAt = false)
    (result : childProbe reject fuel j f = some (pc,cost,v)) :
    ∃ p t a kind o, Coverage.Reached (start j f) p ∧ p.cpu.pc = pc ∧
      step p = .enter t ∧ run t.entry t.child = some a ∧
      handler code reject pc = some kind ∧ kind.rejects (resume t a) a.exit = true ∧
      kind.cost (resume t a) = cost ∧ v = ⟨t.msg.kind,t.child,a.exit,a.gasLeft⟩ ∧
      RejectedChild j f p t a kind o := by
  obtain ⟨edge,reached,ok⟩ := FrameSearch.sound .start result
  cases edge with
  | halted | localStep => contradiction
  | returned p t a =>
    obtain ⟨path,move,ran⟩ := reached
    obtain ⟨kind,seen,settled⟩ := all.returned gate img native path move ran
    have same : image p = code := path.same.trans img
    simp [childEdge,same,seen,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨bad,rfl,rfl,rfl⟩ := ok
    obtain ⟨o,post⟩ := settled bad
    exact ⟨p,t,a,kind,o,path,rfl,move,ran,seen,bad,rfl,rfl,post⟩

end Hence.IR.Auto.ServiceLocalRefusal

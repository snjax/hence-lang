import Hence.IR.Auto.FrameSearch

/-! Classify call failures before a child exists. An exception at the
    instruction aborts the parent directly, without a status word, new
    receipt or opportunity for the continuation to handle the failure. -/
namespace Hence.IR.Auto.CallAbort
open World World.Execution World.Calls
attribute [local irreducible] step run eval

inductive Reason where
  | underflow
  | gas (needed : Nat)
  | staticValue (amount : Nat)
  deriving Repr, DecidableEq

variable {p : Process} {j : State} {f : Frame} {pc fuel : Nat} {why : Reason}

/-- Report the first failing check of beginCall. overhead already
    includes memory growth, access, value and account creation. -/
def reason (p : Process) : Option Reason :=
  match parse ((image p)[p.cpu.pc]?.getD 0) p.cpu.stack with
  | .unsupported => none
  | .underflow => some .underflow
  | .call m =>
    if p.env.gas < overhead p m then some (.gas (overhead p m))
    else if p.env.readOnly && m.transfer != 0 then some (.staticValue m.transfer)
    else none

private theorem forbidden (p : Process) (m : Message) (args gas) :
    p.env.child m.kind m.target args gas = none ↔
      (p.env.readOnly && m.transfer != 0) = true := by
  rcases m with ⟨kind,_⟩
  cases kind <;> simp [Frame.child,Message.transfer]

private theorem invoke_iff (p : Process) (m : Message) :
    invoke p m = .exception ↔ p.env.gas < overhead p m ∨
      (p.env.readOnly && m.transfer != 0) = true := by
  simp only [invoke]
  split
  · simp_all
  next paid =>
    rw [or_iff_right paid]
    split
    next blocked => exact iff_of_true rfl ((forbidden p m _ _).mp blocked)
    next entered =>
      have no := mt (forbidden p m _ _).mpr (by rw [entered]; simp)
      split <;> simp [no]

theorem complete (p : Process) : (reason p).isSome = true ↔ beginCall p = .exception := by
  unfold reason beginCall image
  dsimp only
  cases parse ((p.journal.ledger.code p.env.codeAt)[p.cpu.pc]?.getD 0) p.cpu.stack <;>
    simp only <;> try (simp; done)
  rw [invoke_iff]
  split <;> simp_all <;> omega

theorem opcode_iff {op : UInt8} (atPC : (image p)[p.cpu.pc]?.getD 0 = op)
    (tag : op.toNat = 0xf1 ∨ op.toNat = 0xf4 ∨ op.toNat = 0xfa) :
    step p = .halt .exception 0 ↔ beginCall p = .exception := by
  rcases tag with tag | tag | tag <;>
    (rw [step,EVM.Storage.step,EVM.step]
     dsimp only
     rw [atPC,tag]
     change extra p = .halt .exception 0 ↔ beginCall p = .exception
     rw [extra]
     dsimp only
     rw [atPC,tag]
     cases beginCall p <;> simp)

private theorem opcode {op : UInt8} {xs} (h : parse op xs ≠ .unsupported) :
    op.toNat = 0xf1 ∨ op.toNat = 0xf4 ∨ op.toNat = 0xfa := by
  unfold parse at h
  split at h <;> simp_all

theorem aborts (found : reason p = some why) :
    step p = .halt .exception 0 := by
  have bad := (complete p).mp (Option.isSome_iff_exists.mpr ⟨why,found⟩)
  refine (opcode_iff (p := p) rfl (opcode (xs := p.cpu.stack) ?_)).mpr bad
  intro absent
  simp [reason,absent] at found

def At (j : State) (f : Frame) (pc : Nat) (why : Reason) : Prop :=
  ∃ p, Coverage.Reached (start j f) p ∧ p.cpu.pc = pc ∧ reason p = some why

/-- The converse only needs a reached call, including stack underflow.
    It does not depend on any post-call checks or destination code. -/
theorem inferred (path : Coverage.Reached (start j f) p)
    (bad : beginCall p = .exception) : ∃ why, At j f p.cpu.pc why := by
  obtain ⟨why,found⟩ := Option.isSome_iff_exists.mp ((complete p).mpr bad)
  exact ⟨why,p,path,rfl,found⟩

def select : FrameSearch.Edge → Option (Nat × Reason)
  | .halted p .. => (reason p).map (p.cpu.pc,·)
  | _ => none

def probe (fuel : Nat) (j : State) (f : Frame) :=
  FrameSearch.find select fuel (start j f)

theorem probe_sound (found : probe fuel j f = some (pc,why)) : At j f pc why := by
  obtain ⟨edge,reached,ok⟩ := FrameSearch.sound .start found
  cases edge with
  | halted p ex gas =>
    simp [select] at ok
    exact ⟨p,reached.1,by simp_all⟩
  | localStep | returned => contradiction

theorem At.sound (found : At j f pc why) (native : precompile f.codeAt = false) :
    ∃ p, Coverage.Reached (start j f) p ∧ p.cpu.pc = pc ∧ reason p = some why ∧
      step p = .halt .exception 0 ∧ run j f = some ⟨j,.exception,0,p.observations⟩ := by
  obtain ⟨p,path,pos,bad⟩ := found
  have stop := aborts bad
  exact ⟨p,path,pos,bad,stop,run_of_path native (.refl _) ((path.eval_eq j).trans (halt stop j))⟩

end Hence.IR.Auto.CallAbort

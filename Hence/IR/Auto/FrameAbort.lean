import Hence.IR.Auto.CallAbort

/-! Gas demand at a single EVM step and complete detection of exceptional
    exits from byte zero. Earlier steps may depend on GAS or external
    results. No monotonicity in the frame's initial gas is assumed. -/
namespace Hence.IR.Auto.FrameAbort
open World World.Execution World.Calls
attribute [local irreducible] run eval
set_option maxHeartbeats 500000

/-- A charge threshold (including the SSTORE sentry), a fault at *all*
    gas levels, or an instruction outside the current machine. -/
inductive Demand where
  | gas (amount : Nat)
  | fault
  | unsupported
  deriving Repr, DecidableEq

def Demand.fails : Demand → Nat → Bool
  | .gas n, g => g < n
  | .fault, _ => true
  | .unsupported, _ => false


private def nextDemand (cost guard depth : Nat) :=
  if depth > 1024 then Demand.fault else Demand.gas (max cost guard)

private def callDemand (p : Process) : Demand :=
  match parse ((image p)[p.cpu.pc]?.getD 0) p.cpu.stack with
  | .unsupported => .unsupported
  | .underflow => .fault
  | .call m =>
    if p.env.readOnly && m.transfer != 0 then .fault
    else .gas (overhead p m)

private def copyDemand (mem : Bytes) (dst size : Nat) (rest : List Nat) :=
  nextDemand (3 + 3*EVM.words size + EVM.expand mem dst size) 0 rest.length

private def extraDemand (p : Process) : Demand :=
  let remote := fun x rest =>
    nextDemand (if p.journal.warm (Fin.ofNat _ x) then 100 else 2600) 0 (rest + 1)
  match ((image p)[p.cpu.pc]?.getD 0).toNat, p.cpu.stack with
  | 0x30, stack => nextDemand 2 0 (stack.length+1)
  | 0x31, x::rest => remote x rest.length
  | 0x37, dst::_::size::rest => copyDemand p.cpu.memory dst size rest
  | 0x3b, x::rest => remote x rest.length
  | 0x3d, stack => nextDemand 2 0 (stack.length+1)
  | 0x3e, dst::off::size::rest =>
    if off + size > p.returnData.length then .fault
    else copyDemand p.cpu.memory dst size rest
  | 0x42, stack => nextDemand 2 0 (stack.length+1)
  | 0x47, stack => nextDemand 5 0 (stack.length+1)
  | 0x5a, stack => nextDemand 2 0 (stack.length+1)
  | 0x5c, _::rest => nextDemand 100 0 (rest.length+1)
  | 0x5d, _::_::rest =>
    if p.env.readOnly then .fault
    else nextDemand 100 0 rest.length
  | 0x5e, dst::src::size::rest => copyDemand p.cpu.memory (max dst src) size rest
  | 0x31, _ | 0x37, _ | 0x3b, _ | 0x3e, _ | 0x5c, _ | 0x5d, _ | 0x5e, _ => .fault
  | _, _ => callDemand p

/-- Storage.step calculates memory, log, access and write charges from
    the live frame. For a CALL only the fixed overhead is mandatory. -/
def demand (p : Process) : Demand :=
  match EVM.Storage.step (image p) (Pure.input p.env) (context p.journal p.env)
      p.cpu (project p.journal p.env.owner) with
  | .next cost guard b _ => nextDemand cost guard b.stack.length
  | .halt cost _ _ => .gas cost
  | .exception => .fault
  | .unsupported => extraDemand p

private inductive Verdict where
  | failed (remaining : Nat)
  | unsupported
  | other

private def verdict : Action → Verdict
  | .halt .exception gas => .failed gas
  | .unsupported => .unsupported
  | _ => .other

private def expected : Demand → Nat → Verdict
  | .gas n,g => if g < n then .failed 0 else .other
  | .fault,_ => .failed 0
  | .unsupported,_ => .unsupported

private theorem advance_ok (p fee guard cpu j) :
    verdict (advance p fee guard cpu j) = expected (nextDemand fee guard cpu.stack.length) p.env.gas := by
  unfold nextDemand advance
  split <;> split <;> simp [verdict,expected] <;> omega

private theorem copy_ok (p bs dst off size rest) {mem : Bool} :
    verdict (copy p bs dst off size rest mem) =
      expected (copyDemand p.cpu.memory (cond mem (max dst off) dst) size rest) p.env.gas := by
  unfold copy copyDemand
  dsimp only
  split
  · unfold nextDemand
    split <;> simp [verdict,expected] at * <;> omega
  exact advance_ok ..

private def callAction : Begin Accounts Observation → Action
  | .exception => .halt .exception 0
  | .refused q => .next q
  | .entered t => .enter t
  | .unsupported => .unsupported

private theorem call_ok (p : Process) :
    verdict (callAction (beginCall p)) = expected (callDemand p) p.env.gas := by
  unfold beginCall callDemand image
  dsimp only
  cases parse ((p.journal.ledger.code p.env.codeAt)[p.cpu.pc]?.getD 0) p.cpu.stack <;>
    simp only <;> try rfl
  next m =>
    simp only [invoke]
    split
    next low => split <;> simp [verdict,callAction,expected,low]
    next paid =>
      split
      next blocked => rw [ite_eq_left ((CallAbort.forbidden p m _ _).mp blocked)]; rfl
      next child ok =>
        have good := mt (CallAbort.forbidden p m _ _).mpr (by rw [ok]; simp)
        rw [ite_eq_right good]
        split <;> simp [verdict,callAction,expected,paid]

private theorem verdict_ok (p : Process) : verdict (step p) = expected (demand p) p.env.gas := by
  unfold step demand
  cases EVM.Storage.step (image p) (Pure.input p.env) (context p.journal p.env)
      p.cpu (project p.journal p.env.owner) <;> dsimp only
  · exact advance_ok ..
  · split <;> simp only [expected, *] <;> try rfl
    split <;> rfl
  · rfl
  unfold extra extraDemand
  dsimp only
  split <;> simp only [*] <;>
    first | exact advance_ok .. | exact copy_ok .. | rfl | exact call_ok p | skip
  all_goals split <;> first | exact advance_ok .. | exact copy_ok .. | rfl

theorem gas_independent (p : Process) (gas : Nat) :
    demand {p with env := {p.env with gas}} = demand p := by
  unfold demand extraDemand callDemand image context Pure.input
  rfl

attribute [local irreducible] step

private theorem failed_iff (a : Action) (k : Nat) :
    a = .halt .exception k ↔ verdict a = .failed k := by
  cases a <;> try (simp [verdict]; done)
  case halt e _ => cases e <;> simp [verdict]

private theorem unsupported_iff (a : Action) : a = .unsupported ↔ verdict a = .unsupported := by
  cases a <;> try (simp [verdict]; done)
  case halt e _ => cases e <;> simp [verdict]

/-- Hold the reached PC, stack, memory and journal fixed and vary only
    gas. At equality an instruction with finite demand clears its checks.
    A refusal with status zero is an ordinary step, not an exception. -/
theorem precise (p : Process) (gas left : Nat) :
    step {p with env := {p.env with gas}} = .halt .exception left ↔
      (demand p).fails gas = true ∧ left = 0 := by
  rw [failed_iff, verdict_ok, gas_independent]
  cases demand p <;> simp [Demand.fails,expected,eq_comm (a := 0)] <;> split <;> simp_all <;> omega

theorem unsupported (p : Process) (gas : Nat) :
    step {p with env := {p.env with gas}} = .unsupported ↔ demand p = .unsupported := by
  rw [unsupported_iff, verdict_ok, gas_independent]
  cases demand p <;> simp [expected] <;> split <;> simp

def select : FrameSearch.Edge → Option Process
  | .halted p .exception _ => some p
  | _ => none

/-- Return the full pre-instruction state, including PC, remaining gas
    and earlier observations. The probe skips nested exceptions handled
    by a caller. A short search or an unsupported path gives no witness. -/
def probe (fuel : Nat) (j : State) (f : Frame) : Option Process :=
  if precompile f.codeAt then none else FrameSearch.find select fuel (start j f)

variable {p : Process} {j : State} {f : Frame} {o : Outcome} {fuel : Nat}

theorem probe_sound (found : probe fuel j f = some p) :
    Coverage.Reached (start j f) p ∧ (demand p).fails p.env.gas = true := by
  unfold probe at found
  split at found
  · contradiction
  obtain ⟨edge,reached,ok⟩ := FrameSearch.sound .start found
  cases edge with
  | halted q ex gas =>
    cases ex <;> try contradiction
    cases Option.some.inj ok
    exact ⟨reached.1,((precise p p.env.gas gas).mp reached.2).1⟩
  | localStep | returned => contradiction

theorem rollback (native : precompile f.codeAt = false) (path : Coverage.Reached (start j f) p)
    (low : (demand p).fails p.env.gas = true) :
    run j f = some ⟨j,.exception,0,p.observations⟩ := by
  have stop : step p = .halt .exception 0 := (precise p p.env.gas 0).mpr ⟨low,rfl⟩
  exact run_of_path native (.refl _) ((path.eval_eq j).trans (halt stop j))

private theorem finds (done : drive j fuel p = some o) (bad : o.exit = .exception) :
    ∃ before, FrameSearch.find select fuel p = some before := by
  induction fuel generalizing p with
  | zero => contradiction
  | succ n ih =>
    rw [drive] at done
    rw [FrameSearch.find]
    cases move : step p <;> rw [move] at done
    case next => exact ih done
    case enter t =>
      dsimp only at done ⊢
      split at done
      · contradiction
      next ordinary =>
        rw [ite_eq_right ordinary]
        cases child : drive t.entry n (start t.entry t.child) with
        | none => rw [child] at done; contradiction
        | some o => rw [child] at done; exact ih done
    case halt e gas =>
      cases Option.some.inj done
      change e = .exception at bad
      cases bad
      exact ⟨p,rfl⟩
    case unsupported => contradiction

/-- The canonical fuel of run suffices for every modeled exceptional
    exit. In particular no coverage assumption about other calls is needed. -/
theorem complete (done : run j f = some o) (bad : o.exit = .exception) :
    ∃ before, probe (f.gas+1) j f = some before := by
  rw [run] at done
  unfold probe
  split at done
  · contradiction
  next ordinary =>
    simp only [ite_eq_right ordinary]
    exact finds done bad

end Hence.IR.Auto.FrameAbort

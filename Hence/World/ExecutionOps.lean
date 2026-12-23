import Hence.World.ExecutionPath

namespace Hence.World.Execution

def opcode (p : Process) := ((image p)[p.cpu.pc]?.getD 0).toNat

def next (p : Process) (cost : Nat) (cpu : EVM.Frame) (j : State) : Process :=
  {p with cpu, journal := j, env := {p.env with gas := p.env.gas - cost}}

variable {p : Process} {cost guard k v : Nat} {stack : List Nat} {b : EVM.Frame} {s : State}
  [H : EVM.Hash]

theorem Path.advance (h : step p = Execution.advance p cost guard b s)
    (pos : 0 < cost) (paid : cost ≤ p.env.gas) (safe : guard ≤ p.env.gas)
    (width : b.stack.length ≤ 1024) : Path p (next p cost b s) := by
  apply Path.one
  · rw [h, Execution.advance, ite_eq_right (by omega)]; rfl
  · change p.env.gas - cost < p.env.gas; omega

theorem short (h : step p = advance p cost guard b s)
    (low : p.env.gas < cost) (entry : State) :
    eval entry p = some ⟨entry,.exception,0,p.observations⟩ := by
  rw [advance, ite_eq_left (.inl low)] at h
  exact halt h entry

theorem step_local {s t : EVM.Storage.State}
    (slot : project p.journal p.env.owner = s)
    (h : EVM.Storage.step (image p) (Pure.input p.env) (context p.journal p.env) p.cpu s =
      .next cost guard b t) : step p = advance p cost guard b (patch p.journal p.env.owner t) := by
  rw [step,slot,h]

theorem step_pure (h : EVM.step (image p) (Pure.input p.env) p.cpu = .next cost b) :
    step p = advance p cost 0 b p.journal := by
  rw [step_local rfl (EVM.Storage.step_next h),patch_project]

theorem halt_pure {revert : Bool} {data : Bytes}
    (h : EVM.step (image p) (Pure.input p.env) p.cpu = .halt cost revert data)
    (enough : cost ≤ p.env.gas) : step p =
      .halt (if revert then .reverted data else .returned data) (p.env.gas-cost) := by
  simp only [step,EVM.Storage.step_halt h,ite_eq_right (Nat.not_lt_of_ge enough)]

theorem step_address (op : opcode p = 0x30) :
    step p = advance p 2 0 ⟨p.cpu.pc+1,p.env.owner.val :: p.cpu.stack,p.cpu.memory⟩
      p.journal := by
  unfold opcode at op
  rw [step,EVM.Storage.step,EVM.step]
  dsimp only
  rw [op]
  change extra p = _
  rw [extra]
  dsimp only
  rw [op] <;> rfl

theorem step_timestamp (op : opcode p = 0x42) :
    step p = advance p 2 0 ⟨p.cpu.pc+1,p.journal.ledger.state.timestamp.val :: p.cpu.stack,p.cpu.memory⟩
      p.journal := by
  unfold opcode at op
  rw [step,EVM.Storage.step,EVM.step]
  dsimp only
  rw [op]
  change extra p = _
  rw [extra]
  dsimp only
  rw [op] <;> rfl

theorem step_selfbalance (op : opcode p = 0x47) :
    step p = advance p 5 0 ⟨p.cpu.pc+1,p.journal.ledger.balance p.env.owner :: p.cpu.stack,p.cpu.memory⟩
      p.journal := by
  unfold opcode at op
  rw [step,EVM.Storage.step,EVM.step]
  dsimp only
  rw [op]
  change extra p = _
  rw [extra]
  dsimp only
  rw [op] <;> rfl

theorem step_gas (op : opcode p = 0x5a) :
    step p = advance p 2 0 ⟨p.cpu.pc+1,(p.env.gas - 2) :: p.cpu.stack,p.cpu.memory⟩
      p.journal := by
  unfold opcode at op
  rw [step,EVM.Storage.step,EVM.step]
  dsimp only
  rw [op]
  change extra p = _
  rw [extra]
  dsimp only
  rw [op] <;> rfl

theorem step_returndatasize (op : opcode p = 0x3d) :
    step p = advance p 2 0 ⟨p.cpu.pc+1,p.returnData.length :: p.cpu.stack,p.cpu.memory⟩
      p.journal := by
  unfold opcode at op
  rw [step,EVM.Storage.step,EVM.step]
  dsimp only
  rw [op]
  change extra p = _
  rw [extra]
  dsimp only
  rw [op] <;> rfl

theorem step_tload (op : opcode p = 0x5c)
    (arg : p.cpu.stack = k :: stack) :
    step p = advance p 100 0 ⟨p.cpu.pc+1,p.journal.ledger.state.transient p.env.owner k :: stack,p.cpu.memory⟩
      p.journal := by
  unfold opcode at op
  rw [step,EVM.Storage.step,EVM.step]
  dsimp only
  rw [op]
  change extra p = _
  rw [extra]
  dsimp only
  rw [op,arg] <;> rfl

theorem step_tstore (op : opcode p = 0x5d)
    (arg : p.cpu.stack = k :: v :: stack) (rw : p.env.readOnly = false) :
    step p = advance p 100 0 ⟨p.cpu.pc+1,stack,p.cpu.memory⟩
      (writeTransient p.journal p.env.owner k v) := by
  unfold opcode at op
  rw [step,EVM.Storage.step,EVM.step]
  dsimp only
  rw [op]
  change extra p = _
  rw [extra]
  dsimp only
  rw [op,arg,rw] <;> rfl

theorem step_tstore_static (op : opcode p = 0x5d)
    (arg : p.cpu.stack = k :: v :: stack) (ro : p.env.readOnly = true) :
    step p = .halt .exception 0 := by
  unfold opcode at op
  rw [step,EVM.Storage.step,EVM.step]
  dsimp only
  rw [op]
  change extra p = _
  rw [extra]
  dsimp only
  rw [op,arg,ro] <;> rfl

theorem Path.pure (path : EVM.Path (image p) (Pure.input p.env) p.cpu cost b)
    (paid : cost ≤ p.env.gas) : Path p (next p cost b p.journal) := by
  have h := Path.storage (p := p) (EVM.Storage.Path.ofPure path) paid
  simpa only [applyStorage,patch_project,next] using h

theorem pure_short (path : EVM.Path (image p) (Pure.input p.env) p.cpu cost b)
    (low : p.env.gas < cost) (entry : State) :
    eval entry p = some ⟨entry,.exception,0,p.observations⟩ :=
  storage_short (EVM.Storage.Path.ofPure path) low entry

end Hence.World.Execution

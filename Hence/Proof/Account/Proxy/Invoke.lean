import Hence.Proof.Account.Proxy.Prepare

namespace Hence.Proof.Account.Proxy
open World World.Calls World.Execution
set_option maxRecDepth 9000
set_option maxHeartbeats 650000

def message (d : Config) (j : State) (f : Frame) : Message :=
  ⟨.delegateCall,Fin.ofNat _ (d.word ((localState j f).current tag)),
    f.gas - prepareFee j f,0,f.data.length,0,d.width,[]⟩

def fee (d : Config) (j : State) (f : Frame) := overhead (before d j f) (message d j f)

/-- Gas available for forwarding after memory and cold-code charges. -/
def budget (d : Config) (j : State) (f : Frame) :=
  f.gas - prepareFee j f - fee d j f

def grant (d : Config) (j : State) (f : Frame) :=
  budget d j f - budget d j f / 64

def padded (d : Config) (j : State) (f : Frame) : Bytes :=
  EVM.slice f.data 0 ((message d j f).memorySize f.data)

namespace Delegate

/-- Frame f carries the bytes and gas seen by the relay model. The real
    parent retains its original input and a relocated continuation PC. -/
def site (d : Config) (j : State) (f : Frame) (pc : Nat) (raw : Bytes) : Process :=
  let p := before d j f
  {p with env := {p.env with data := raw}, cpu := {p.cpu with pc}}

def suspended (d : Config) (j : State) (f : Frame) (pc : Nat) (raw : Bytes) : Process :=
  {env := {f with data := raw, gas := budget d j f - grant d j f}
   cpu := ⟨pc+1,[],padded d j f⟩
   journal := (patch j f.owner (localState j f)).touch (message d j f).target}

def ticket (d : Config) (j : State) (f : Frame) (pc : Nat) (raw : Bytes) : Call :=
  ⟨suspended d j f pc raw, message d j f, {f with codeAt := (message d j f).target, gas := grant d j f}⟩

def declined (d : Config) (j : State) (f : Frame) (pc : Nat) (raw : Bytes) : Process :=
  finishCall (ticket d j f pc raw) ⟨(suspended d j f pc raw).journal,.refused,grant d j f,[]⟩

variable {pc : Nat} {raw : Bytes} {d : Config} {j : State} {f : Frame}

private theorem arguments (d : Config) (j : State) (f : Frame) :
    EVM.slice (padded d j f) 0 f.data.length = f.data := by
  have size : f.data.length ≤ (message d j f).memorySize f.data := by
    unfold Message.memorySize EVM.words
    omega
  simp [padded,EVM.slice,List.take_of_length_le size]

theorem dispatch (op : opcode (site d j f pc raw) = 0xf4) :
    beginCall (site d j f pc raw) =
      if f.gas - prepareFee j f < fee d j f then .exception
      else if 1024 ≤ j.depth then .refused (declined d j f pc raw)
      else .entered (ticket d j f pc raw) := by
  have parseCall : beginCall (site d j f pc raw) = invoke (site d j f pc raw) (message d j f) := by
    rw [beginCall]
    have h : ((image (site d j f pc raw))[pc]?.getD 0) = 0xf4 :=
      UInt8.toNat_inj.mp op
    change (match parse (((image (site d j f pc raw))[pc]?).getD 0) _ with
       | .unsupported => _
       | .underflow => _
       | .call m => _) = _
    rw [h]
    rfl
  rw [parseCall,invoke]
  have paid : forwarded (budget d j f) (message d j f).requested = grant d j f := by
    apply Nat.min_eq_right
    change _ ≤ f.gas - prepareFee j f
    unfold budget
    omega
  change (if f.gas - prepareFee j f < fee d j f then _ else _) = _
  split
  next => rfl
  next =>
    have echo : EVM.slice (EVM.slice (site d j f pc raw).cpu.memory 0
        ((message d j f).memorySize (site d j f pc raw).cpu.memory))
        (message d j f).inOffset (message d j f).inSize = f.data := arguments d j f
    dsimp only
    unfold budget fee at paid
    change forwarded ((site d j f pc raw).env.gas - overhead (site d j f pc raw) (message d j f))
      (message d j f).requested = grant d j f at paid
    rw [echo, paid, show stipend (message d j f) = 0 from rfl, Nat.add_zero]
    change (if j.depth + 1 > 1024 ∨ j.ledger.balance f.owner < 0 then
      Begin.refused (declined d j f pc raw) else Begin.entered (ticket d j f pc raw)) = _
    simp only [show (j.depth + 1 > 1024 ∨ j.ledger.balance f.owner < 0) = (1024 ≤ j.depth) by
      apply propext; omega]

theorem delegateStep (op : opcode (site d j f pc raw) = 0xf4) :
    step (site d j f pc raw) =
      if f.gas - prepareFee j f < fee d j f then .halt .exception 0
      else if 1024 ≤ j.depth then .next (declined d j f pc raw)
      else .enter (ticket d j f pc raw) := by
  unfold opcode at op
  rw [step,EVM.Storage.step,EVM.step]
  dsimp only
  rw [op]
  change extra (site d j f pc raw) = _
  rw [extra]
  dsimp only
  rw [op,dispatch op]
  by_cases low : f.gas - prepareFee j f < fee d j f
  · rw [ite_eq_left low,ite_eq_left low]; rfl
  rw [ite_eq_right low, ite_eq_right low]
  by_cases deep : 1024 ≤ j.depth
  · rw [ite_eq_left deep,ite_eq_left deep]; rfl
  · rw [ite_eq_right deep,ite_eq_right deep]; rfl

theorem refusal (op : opcode (site d j f pc raw) = 0xf4)
    (paid : fee d j f ≤ f.gas - prepareFee j f) (deep : 1024 ≤ j.depth) :
    Path (site d j f pc raw) (declined d j f pc raw) := by
  apply Path.one
  · rw [delegateStep op,ite_eq_right (Nat.not_lt.mpr paid),ite_eq_left deep]
  · have large : 0 < fee d j f := by
      unfold fee overhead
      dsimp only
      split <;> omega
    change budget d j f - grant d j f + grant d j f < f.gas - prepareFee j f
    unfold grant budget
    omega

end Delegate

def paused (d : Config) (j : State) (f : Frame) : Process :=
  {env := {f with gas := budget d j f - grant d j f}
   cpu := ⟨72,[],padded d j f⟩
   journal := (patch j f.owner (localState j f)).touch (message d j f).target}

def child (d : Config) (j : State) (f : Frame) : Frame :=
  {f with codeAt := (message d j f).target, gas := grant d j f}

def ticket (d : Config) (j : State) (f : Frame) : Call :=
  ⟨paused d j f, message d j f, child d j f⟩

def declined (d : Config) (j : State) (f : Frame) : Process :=
  finishCall (ticket d j f) ⟨(paused d j f).journal,.refused,grant d j f,[]⟩

variable {d : Config} {j : State} {f : Frame}

theorem delegateOpcode (loaded : j.ledger.code f.codeAt = d.runtime) :
    opcode (Delegate.site d j f (before d j f).cpu.pc f.data) = 0xf4 := by
  rw [opcode,show image (Delegate.site d j f (before d j f).cpu.pc f.data) = d.runtime from loaded]
  rfl

theorem dispatch (loaded : j.ledger.code f.codeAt = d.runtime) :
    beginCall (before d j f) =
      if f.gas - prepareFee j f < fee d j f then .exception
      else if 1024 ≤ j.depth then .refused (declined d j f)
      else .entered (ticket d j f) :=
  Delegate.dispatch (delegateOpcode loaded)

theorem delegateStep (loaded : j.ledger.code f.codeAt = d.runtime) :
    step (before d j f) =
      if f.gas - prepareFee j f < fee d j f then .halt .exception 0
      else if 1024 ≤ j.depth then .next (declined d j f)
      else .enter (ticket d j f) :=
  Delegate.delegateStep (delegateOpcode loaded)

theorem refusal (loaded : j.ledger.code f.codeAt = d.runtime)
    (paid : fee d j f ≤ f.gas - prepareFee j f) (deep : 1024 ≤ j.depth) :
    Path (before d j f) (declined d j f) :=
  Delegate.refusal (delegateOpcode loaded) paid deep

end Hence.Proof.Account.Proxy

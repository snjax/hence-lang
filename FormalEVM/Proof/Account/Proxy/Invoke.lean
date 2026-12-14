import FormalEVM.Proof.Account.Proxy.Prepare

namespace FormalEVM.Proof.Account.Proxy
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

private theorem arguments (d : Config) (j : State) (f : Frame) :
    EVM.slice (padded d j f) 0 f.data.length = f.data := by
  have size : f.data.length ≤ (message d j f).memorySize f.data := by
    unfold Message.memorySize EVM.words
    omega
  simp [padded,EVM.slice,List.take_of_length_le size]

theorem dispatch (loaded : j.ledger.code f.codeAt = d.runtime) :
    beginCall (before d j f) =
      if f.gas - prepareFee j f < fee d j f then .exception
      else if 1024 ≤ j.depth then .refused (declined d j f)
      else .entered (ticket d j f) := by
  have parseCall : beginCall (before d j f) = invoke (before d j f) (message d j f) := by
    rw [beginCall]
    change (match parse (((image (before d j f))[71]?).getD 0) _ with
       | .unsupported => _
       | .underflow => _
       | .call m => _) = _
    rw [show image (before d j f) = d.runtime from loaded]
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
    have echo : EVM.slice (EVM.slice (before d j f).cpu.memory 0
        ((message d j f).memorySize (before d j f).cpu.memory))
        (message d j f).inOffset (message d j f).inSize = f.data := arguments d j f
    dsimp only
    unfold budget fee at paid
    change forwarded ((before d j f).env.gas - overhead (before d j f) (message d j f))
      (message d j f).requested = grant d j f at paid
    rw [echo, paid, show stipend (message d j f) = 0 from rfl, Nat.add_zero]
    change (if j.depth + 1 > 1024 ∨ j.ledger.balance f.owner < 0 then
      Begin.refused (declined d j f) else Begin.entered (ticket d j f)) = _
    simp only [show (j.depth + 1 > 1024 ∨ j.ledger.balance f.owner < 0) = (1024 ≤ j.depth) by
      apply propext; omega]

theorem delegateStep (loaded : j.ledger.code f.codeAt = d.runtime) :
    step (before d j f) =
      if f.gas - prepareFee j f < fee d j f then .halt .exception 0
      else if 1024 ≤ j.depth then .next (declined d j f)
      else .enter (ticket d j f) := by
  have op : opcode (before d j f) = 0xf4 := by
    rw [opcode,show image (before d j f) = d.runtime from loaded]
    rfl
  unfold opcode at op
  rw [step,EVM.Storage.step,EVM.step]
  dsimp only
  rw [op]
  change extra (before d j f) = _
  rw [extra]
  dsimp only
  rw [op,dispatch loaded]
  by_cases low : f.gas - prepareFee j f < fee d j f
  · rw [ite_eq_left low,ite_eq_left low]; rfl
  rw [ite_eq_right low, ite_eq_right low]
  by_cases deep : 1024 ≤ j.depth
  · rw [ite_eq_left deep,ite_eq_left deep]; rfl
  · rw [ite_eq_right deep,ite_eq_right deep]; rfl

theorem refusal (loaded : j.ledger.code f.codeAt = d.runtime)
    (paid : fee d j f ≤ f.gas - prepareFee j f) (deep : 1024 ≤ j.depth) :
    Path (before d j f) (declined d j f) := by
  apply Path.one
  · rw [delegateStep loaded,ite_eq_right (Nat.not_lt.mpr paid),ite_eq_left deep]
  · have large : 0 < fee d j f := by
      unfold fee overhead
      dsimp only
      split <;> omega
    change budget d j f - grant d j f + grant d j f < f.gas - prepareFee j f
    unfold grant budget
    omega

end FormalEVM.Proof.Account.Proxy

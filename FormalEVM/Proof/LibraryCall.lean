import FormalEVM.Proof.LibraryABI
import FormalEVM.World.ExecutionCall

/-! STATICCALL to a verified library, after CALLDATACOPY of the first 68 bytes.
    The parent can be static or non-static. Its account pays no ETH. -/
namespace FormalEVM.Proof.LibraryCall
open World World.Calls World.Execution

def mem (raw : Bytes) := EVM.put [] 0 (EVM.slice raw 0 68)
def buffer (raw : Bytes) := EVM.slice (mem raw) 0 96
def args (raw : Bytes) : EVM.Input := ⟨EVM.slice raw 0 68,0⟩

def fee (p : Process) (a : Address) : Nat :=
  if p.journal.warm a then 100 else 2600

def grant (p : Process) (a : Address) :=
  forwarded (p.env.gas - fee p a) p.env.gas

def child (p : Process) (a : Address) (raw : Bytes) : Frame :=
  ⟨a,a,p.env.owner,0,(args raw).data,grant p a,true⟩

structure Reply where
  paid : Nat
  success : Bool
  output : Bytes
  observed : List Observation

def reply (p : Process) (a : Address) (raw : Bytes) (b : EVM.Bill) : Reply :=
  if p.journal.depth + 1 > 1024 then ⟨fee p a,false,[],[]⟩
  else if grant p a < b.cost then
    ⟨fee p a + grant p a,false,[],[⟨.staticCall,child p a raw,.exception,0⟩]⟩
  else
    let exit := if b.reverted then Exit.reverted b.data else Exit.returned b.data
    ⟨fee p a + b.cost,!b.reverted,b.data,
      [⟨.staticCall,child p a raw,exit,grant p a - b.cost⟩]⟩

def next (p : Process) (a : Address) (raw : Bytes) (b : EVM.Bill) : Process :=
  let r := reply p a raw b
  { env := {p.env with gas := p.env.gas - r.paid}
    journal := p.journal.touch a
    cpu := ⟨p.cpu.pc+1,[if r.success then 1 else 0],EVM.put (buffer raw) 0 (r.output.take 32)⟩
    returnData := r.output
    observations := p.observations ++ r.observed }

variable {p : Process} {a : Address} {raw : Bytes} {b : EVM.Bill}

@[simp] theorem journal : (next p a raw b).journal = p.journal.touch a := rfl
@[simp] theorem codeAt : (next p a raw b).env.codeAt = p.env.codeAt := rfl

theorem shape : (next p a raw b).cpu =
    ⟨p.cpu.pc+1,[if (reply p a raw b).success then 1 else 0],
      EVM.put (buffer raw) 0 ((reply p a raw b).output.take 32)⟩ := rfl

theorem funded (depth : p.journal.depth + 1 ≤ 1024) (enough : b.cost ≤ grant p a) :
    reply p a raw b = ⟨fee p a + b.cost,!b.reverted,b.data,
      [⟨.staticCall,child p a raw,if b.reverted then .reverted b.data else .returned b.data,
        grant p a - b.cost⟩]⟩ := by
  rw [reply,ite_eq_right (Nat.not_lt.mpr depth),ite_eq_right (Nat.not_lt.mpr enough)]

@[simp] theorem args_length (raw : Bytes) : (args raw).data.length = 68 := by
  simp [args,EVM.slice]
  omega

theorem mem_eq (raw : Bytes) : mem raw = (args raw).data := by
  change EVM.put [] 0 (args raw).data = _
  have full : (args raw).data.isEmpty = false := List.isEmpty_eq_false_iff.mpr (by
    intro h
    have size := args_length raw
    rw [h] at size
    contradiction)
  simp [EVM.put,full,EVM.slice]

@[simp] theorem mem_length (raw : Bytes) : (mem raw).length = 68 := by
  rw [mem_eq,args_length]

theorem buffer_eq (raw : Bytes) : buffer raw = (args raw).data ++ List.replicate 28 0 := by
  unfold buffer EVM.slice
  rw [mem_eq,List.drop_zero,List.take_of_length_le (by rw [args_length]; decide)]
  dsimp only
  rw [args_length]

@[simp] theorem buffer_length (raw : Bytes) : (buffer raw).length = 96 := by
  rw [buffer_eq,List.length_append,args_length,List.length_replicate]

private theorem copied (raw : Bytes) : EVM.slice (buffer raw) 0 68 = (args raw).data := by
  have cut : (buffer raw).take 68 = (args raw).data := by
    rw [buffer_eq,← args_length raw,List.take_left]
  rw [EVM.slice,List.drop_zero,cut,args_length]
  simp

theorem grant_le (p : Process) (a : Address) : grant p a ≤ p.env.gas - fee p a := by
  unfold grant forwarded
  omega

private def message (p : Process) (a : Address) : Message :=
  ⟨.staticCall,a,p.env.gas,0,68,0,32,[]⟩

private def ticket (p : Process) (a : Address) (raw : Bytes) : Call :=
  let paused : Process :=
    { env := {p.env with gas := p.env.gas - fee p a - grant p a}
      cpu := ⟨p.cpu.pc+1,[],buffer raw⟩
      journal := p.journal.touch a
      observations := p.observations }
  ⟨paused,message p a,child p a raw⟩

private def declined (p : Process) (a : Address) (raw : Bytes) : Process :=
  finishCall (ticket p a raw) ⟨p.journal.touch a,.refused,grant p a,[]⟩

variable (op : (image p)[p.cpu.pc]? = some 0xfa)
    (stack : p.cpu.stack = [p.env.gas,a.val,0,68,0,32])
    (memory : p.cpu.memory = mem raw)

include op stack memory in
private theorem dispatch :
    beginCall p = if p.env.gas < fee p a then .exception
      else if p.journal.depth + 1 > 1024 then .refused (declined p a raw)
      else .entered (ticket p a raw) := by
  have decoded : beginCall p = invoke p (message p a) := by
    change (match parse ((image p)[p.cpu.pc]?.getD 0) p.cpu.stack with
       | .unsupported => _
       | .underflow => _
       | .call m => _) = _
    rw [op,stack]
    have addr : Fin.ofNat (2^160) a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
    change invoke p ⟨.staticCall,Fin.ofNat _ a.val,p.env.gas,0,68,0,32,[]⟩ = _
    rw [addr]
    rfl
  have size : (message p a).memorySize p.cpu.memory = 96 := by
    rw [Message.memorySize,memory,mem_length]
    dsimp only [message]
    decide
  have pricing : overhead p (message p a) = fee p a := by
    unfold overhead
    rw [size,memory,mem_length]
    change 0 + fee p a + 0 = _
    omega
  rw [decoded,invoke,pricing,size]
  split
  · rfl
  dsimp only
  rw [memory]
  have echo : EVM.slice (EVM.slice (mem raw) 0 96)
      (message p a).inOffset (message p a).inSize = (args raw).data := copied raw
  rw [echo]
  change (if p.journal.depth + 1 > 1024 ∨ p.journal.ledger.balance p.env.owner < 0 then
    Begin.refused (declined p a raw) else Begin.entered (ticket p a raw)) = _
  simp only [Nat.not_lt_zero,or_false]

include op stack memory in
private theorem execute :
    step p = if p.env.gas < fee p a then .halt .exception 0
      else if p.journal.depth + 1 > 1024 then .next (declined p a raw)
      else .enter (ticket p a raw) := by
  have tag : ((image p)[p.cpu.pc]?.getD 0).toNat = 0xfa := by rw [op]; rfl
  rw [step,EVM.Storage.step,EVM.step]
  dsimp only
  rw [tag]
  change extra p = _
  rw [extra]
  dsimp only
  rw [tag,dispatch op stack memory]
  by_cases low : p.env.gas < fee p a
  · rw [ite_eq_left low,ite_eq_left low]
    rfl
  rw [ite_eq_right low,ite_eq_right low]
  by_cases deep : p.journal.depth + 1 > 1024
  · rw [ite_eq_left deep,ite_eq_left deep]; rfl
  · rw [ite_eq_right deep,ite_eq_right deep]; rfl

include op stack memory in
theorem short (low : p.env.gas < fee p a) (entry : State) :
    eval entry p = some ⟨entry,.exception,0,p.observations⟩ := by
  have stopped : step p = .halt .exception 0 := by
    rw [execute op stack memory,ite_eq_left low]
  exact Execution.halt stopped entry

private theorem refused (deep : p.journal.depth + 1 > 1024) :
    declined p a raw = next p a raw b := by
  have left := Nat.sub_add_cancel (grant_le p a)
  simp only [declined,finishCall,ticket,next,reply,ite_eq_left deep,left,List.append_nil]
  rfl

private theorem metered (b : EVM.Bill) (t : Call) :
    (Pure.expected (O := Observation) b t.entry t.child.gas).gasLeft ≤ t.child.gas := by
  unfold Pure.expected
  split <;> dsimp <;> omega

private theorem resumed (depth : p.journal.depth + 1 ≤ 1024) :
    resume (ticket p a raw) (Pure.expected b (ticket p a raw).entry (grant p a)) =
      next p a raw b := by
  have ok := Nat.not_lt.mpr depth
  by_cases low : grant p a < b.cost
  · simp only [Pure.expected,ite_eq_left low,next,reply,ite_eq_right ok,← Nat.sub_sub]
    rfl
  have spent : p.env.gas - fee p a - grant p a + (grant p a - b.cost) =
      p.env.gas - (fee p a + b.cost) := by
    have := grant_le p a
    omega
  simp only [Pure.expected,ite_eq_right low,next,reply,ite_eq_right ok,resume,finishCall,ticket,spent]
  cases b with
  | mk cost reverted data => cases reverted <;> rfl

variable {c : DSL.Contract} {init rt : Bytes} {base total : Nat}
    {invalid unknown : EVM.Input → Nat} {rs : List LibraryABI.Row}

theorem checked (cert : LibraryABI.Certified c init rt base total invalid unknown rs)
    (op : (image p)[p.cpu.pc]? = some 0xfa)
    (stack : p.cpu.stack = [p.env.gas,a.val,0,68,0,32])
    (memory : p.cpu.memory = mem raw)
    (native : precompile a = false) (installed : p.journal.ledger.code a = rt)
    (paid : fee p a ≤ p.env.gas) :
    Path p (next p a raw (LibraryABI.invoice rs invalid unknown (args raw))) := by
  by_cases deep : p.journal.depth + 1 > 1024
  · rw [← refused deep]
    apply Path.one
    · rw [execute op stack memory,ite_eq_right (Nat.not_lt.mpr paid),ite_eq_left deep]
    · change p.env.gas - fee p a - grant p a + grant p a < p.env.gas
      have := grant_le p a
      have positive : 0 < fee p a := by unfold fee; split <;> decide
      omega
  have entered : beginCall p = .entered (ticket p a raw) := by
    rw [dispatch op stack memory,ite_eq_right (Nat.not_lt.mpr paid),ite_eq_right deep]
  rw [← resumed (Nat.le_of_not_lt deep)]
  apply Path.enter entered _ (metered _ _)
  exact cert.installed (ticket p a raw).entry (child p a raw) native installed

end FormalEVM.Proof.LibraryCall

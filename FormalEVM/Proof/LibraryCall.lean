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

end FormalEVM.Proof.LibraryCall

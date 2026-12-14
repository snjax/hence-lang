import FormalEVM.World.ExecutionOps
import FormalEVM.World.Metered
import FormalEVM.World.Wire

/-! GAS and STATICCALL for a balanceOf(address(this)) query.
    The child is an arbitrary address. No return type, amount, success
    status or bytecode is assumed by the instruction semantics. -/
namespace FormalEVM.World.Execution.Balance
open Calls
set_option maxRecDepth 8000

def query (self : Address) : Bytes :=
  EVM.write 4 0x70a08231 ++ EVM.write 32 self.val

def buffer (self : Address) := query self ++ List.replicate 28 0

def fee (p : Process) (token : Address) : Nat :=
  2 + if p.journal.warm token then 100 else 2600

def grant (p : Process) (token : Address) :=
  forwarded (p.env.gas - fee p token) (p.env.gas - 2)

def entry (p : Process) (token : Address) : State :=
  {p.journal.touch token with depth := p.journal.depth + 1}

def child (p : Process) (token : Address) : Frame :=
  ⟨token,token,p.env.owner,0,query p.env.owner,grant p token,true⟩

def memory (p : Process) (e : Exit) : Bytes :=
  EVM.put (buffer p.env.owner) 0 ((data e).take 32)

def stop (p : Process) (token : Address) : Outcome :=
  ⟨p.journal.touch token,.refused,grant p token,[]⟩

def finish (p : Process) (token : Address) (rest : List Nat) (a : Outcome) : Process :=
  { env := {p.env with gas := p.env.gas - fee p token - grant p token + a.gasLeft}
    cpu := ⟨p.cpu.pc+2,(if a.exit.success then 1 else 0)::rest,memory p a.exit⟩
    journal := {a.finish (p.journal.touch token) with depth := p.journal.depth}
    returnData := data a.exit
    observations := p.observations ++ (⟨.staticCall,child p token,a.exit,a.gasLeft⟩ :: a.observed) }

/-- Depth refusal is not an observed child frame. -/
def declined (p : Process) (token : Address) (rest : List Nat) : Process :=
  {finish p token rest (stop p token) with observations := p.observations}

structure Site (p : Process) (token : Address) (rest : List Nat) : Prop where
  op : opcode p = 0x5a
  call : (image p)[p.cpu.pc+1]? = some 0xfa
  stack : p.cpu.stack = token.val::0::36::0::32::rest
  memory : p.cpu.memory = query p.env.owner
  width : rest.length ≤ 1018

variable {p : Process} {token : Address} {rest : List Nat} {a : Outcome}

@[simp] theorem query_length (self : Address) : (query self).length = 36 := by
  simp [query]

@[simp] theorem buffer_length (self : Address) : (buffer self).length = 64 := by
  simp [buffer]

private theorem front (xs ys : Bytes) :
    EVM.read xs.length (xs ++ ys) = EVM.read xs.length xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [EVM.read,ih]

theorem selector (self : Address) : EVM.read 4 (query self) = 0x70a08231 := by
  have h := front (EVM.write 4 0x70a08231) (EVM.write 32 self.val)
  rw [EVM.write_length,EVM.read_write] at h
  exact h.trans (Nat.mod_eq_of_lt (by decide))

theorem account (self : Address) : EVM.read 32 ((query self).drop 4) = self.val := by
  have front : (query self).drop 4 = EVM.write 32 self.val := rfl
  rw [front,EVM.read_write,Nat.mod_eq_of_lt]
  exact Nat.lt_trans self.isLt (by decide)

theorem children (p : Process) (token : Address) :
    p.env.child .staticCall token (query p.env.owner) (grant p token) = some (child p token) := rfl

theorem fee_pos (p : Process) (token : Address) : 2 < fee p token := by
  unfold fee; split <;> decide

theorem grant_le (p : Process) (token : Address) :
    grant p token ≤ p.env.gas - fee p token := by
  unfold grant forwarded
  omega

theorem metered (ran : run (entry p token) (child p token) = some a) :
    a.gasLeft ≤ grant p token := Execution.metered ran

theorem shape (p : Process) (token : Address) (rest : List Nat) (a : Outcome) :
    (finish p token rest a).cpu =
      ⟨p.cpu.pc+2,(if a.exit.success then 1 else 0)::rest,memory p a.exit⟩ := rfl

@[simp] theorem returnData (p : Process) (token : Address) (rest : List Nat) (a : Outcome) :
    (finish p token rest a).returnData = data a.exit := rfl

@[simp] theorem depth (p : Process) (token : Address) (rest : List Nat) (a : Outcome) :
    (finish p token rest a).journal.depth = p.journal.depth := rfl

end FormalEVM.World.Execution.Balance

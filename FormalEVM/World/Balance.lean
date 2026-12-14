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

theorem exactGas (ran : run (entry p token) (child p token) = some a) (rest : List Nat) :
    (finish p token rest a).env.gas =
      p.env.gas - (fee p token + (grant p token - a.gasLeft)) := by
  have charged := metered ran
  have reserved := grant_le p token
  change p.env.gas - fee p token - grant p token + a.gasLeft = _
  omega

theorem spent (ran : run (entry p token) (child p token) = some a) (rest : List Nat) :
    (finish p token rest a).env.gas ≤ p.env.gas - fee p token := by
  rw [exactGas ran]
  omega

theorem observed (ran : run (entry p token) (child p token) = some a) (rest : List Nat) :
    (finish p token rest a).observations =
      p.observations ++ (⟨.staticCall,child p token,a.exit,a.gasLeft⟩ :: a.observed) ∧
    ∀ o ∈ a.observed, o.frame.readOnly = true :=
  ⟨rfl,(readOnly ran rfl).2⟩

theorem rollback (failed : a.exit.success = false) :
    (finish p token rest a).journal = p.journal.touch token := by
  simp only [finish,a.rollback _ failed]
  rfl

theorem ledger (ran : run (entry p token) (child p token) = some a) (rest : List Nat) :
    (finish p token rest a).journal.ledger = p.journal.ledger := by
  simp only [finish,Attempt.finish]
  split
  · exact (readOnly ran rfl).1
  · rfl

theorem image_eq (ran : run (entry p token) (child p token) = some a) (rest : List Nat) :
    image (finish p token rest a) = image p := by rw [image,ledger ran]; rfl

theorem selfbalance (ran : run (entry p token) (child p token) = some a) (rest : List Nat) :
    (finish p token rest a).journal.ledger.balance (finish p token rest a).env.owner =
      p.journal.ledger.balance p.env.owner := by rw [ledger ran]; rfl

theorem storage (ran : run (entry p token) (child p token) = some a) (rest : List Nat) :
    (finish p token rest a).journal.ledger.state = p.journal.ledger.state := by
  rw [ledger ran]

theorem logs (ran : run (entry p token) (child p token) = some a) (rest : List Nat) :
    (finish p token rest a).journal.ledger.state.logs = p.journal.ledger.state.logs := by
  rw [ledger ran]

theorem declined_journal (p : Process) (token : Address) (rest : List Nat) :
    (declined p token rest).journal = p.journal.touch token :=
  rollback (rest:=rest) (a := stop p token) rfl

theorem declined_gas (p : Process) (token : Address) (rest : List Nat) :
    (declined p token rest).env.gas = p.env.gas - fee p token :=
  Nat.sub_add_cancel (grant_le p token)

theorem declined_cpu (p : Process) (token : Address) (rest : List Nat) :
    (declined p token rest).cpu = ⟨p.cpu.pc+2,0::rest,buffer p.env.owner⟩ := rfl

theorem memory_length (p : Process) (e : Exit) : (memory p e).length = 64 := by
  unfold memory EVM.put
  split <;> simp [EVM.slice] <;> omega

theorem copied (p : Process) (e : Exit) (full : 32 ≤ (data e).length) :
    EVM.read 32 (memory p e) = EVM.read 32 (data e) := by
  have len : ((data e).take 32).length = 32 := by rw [List.length_take,Nat.min_eq_left full]
  have nonempty : ((data e).take 32).isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr (fun bad => by rw [bad] at len; contradiction)
  have echo (tail : Bytes) :
      EVM.read 32 ((data e).take 32 ++ tail) = EVM.read 32 ((data e).take 32) := by
    simpa only [len] using front ((data e).take 32) tail
  have original := echo ((data e).drop 32)
  rw [List.take_append_drop] at original
  simp only [memory,EVM.put,nonempty,Bool.false_eq_true,↓reduceIte,EVM.slice,List.take_zero,
    List.length_nil,Nat.sub_zero,List.replicate_zero,List.nil_append]
  exact (echo _).trans original.symm

theorem mload {bs : Bytes} (ok : a.exit = .returned bs) (full : 32 ≤ bs.length) :
    EVM.read 32 (finish p token rest a).cpu.memory = EVM.read 32 bs := by
  change EVM.read 32 (memory p a.exit) = _
  rw [ok]
  exact copied _ (.returned bs) full

theorem decode {bs : Bytes} (full : 32 ≤ bs.length) :
    Wire.decode .uint (.returned bs) = .value (EVM.read 32 bs) := by
  have nonempty : bs.isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr (fun bad => by rw [bad] at full; contradiction)
  have fits : DSL.Ty.uint.fits (EVM.read 32 bs) = true := decide_eq_true (EVM.read_lt 32 bs)
  simp [Wire.decode,nonempty,Nat.not_lt_of_ge full,fits]

end FormalEVM.World.Execution.Balance

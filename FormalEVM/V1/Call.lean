import FormalEVM.V1.Packet
import FormalEVM.V1.Code
import FormalEVM.Token.External
import FormalEVM.World.Straight

namespace FormalEVM.V1
open World World.Execution World.Calls
set_option maxRecDepth 12000

structure Site where
  pc : Nat
  target : Address
  packet : Packet
  rest : List Nat

namespace Site
variable (c : Site) (p : Process)

def atCall : Process :=
  {p with cpu := ⟨c.pc,p.env.gas::c.target.val::0::28::c.packet.size::0::32::c.rest,c.packet.memory⟩}

def request : Message :=
  ⟨.call 0,c.target,p.env.gas,28,c.packet.size,0,32,c.rest⟩

def fee := if p.journal.warm c.target then 100 else 2600
def budget := p.env.gas - c.fee p
def offer := forwarded (c.budget p) p.env.gas

def child : Frame :=
  ⟨c.target,c.target,p.env.owner,0,c.packet.input.data,c.offer p,p.env.readOnly⟩

def paused : Process :=
  {env := {p.env with gas := c.budget p - c.offer p},
    cpu := ⟨c.pc+1,c.rest,c.packet.memory⟩,
    journal := p.journal.touch c.target, observations := p.observations}

def ticket : Call := ⟨c.paused p,c.request p,c.child p⟩

def refused : Process := finishCall (c.ticket p) ⟨(c.paused p).journal,.refused,c.offer p,[]⟩

private theorem memory : (c.request p).memorySize (c.atCall p).cpu.memory = 128 := by
  change (c.request p).memorySize c.packet.memory = 128
  rw [Message.memorySize,Packet.memory_length]
  rcases c with ⟨_,⟨_,_⟩,⟨b,_,_,_,_⟩,_⟩
  cases b <;> simp only [request,Packet.size,Packet.method,Token.header,Bool.false_eq_true,↓reduceIte] <;> decide

private theorem pad : EVM.slice c.packet.memory 0 128 = c.packet.memory := by
  rw [EVM.slice]
  simp only [List.drop_zero,List.take_of_length_le (Nat.le_of_eq c.packet.memory_length),
    Packet.memory_length]
  simp

theorem overhead_eq : overhead (c.atCall p) (c.request p) = c.fee p := by
  rw [overhead,c.memory p]
  change EVM.memCost 128 - EVM.memCost c.packet.memory.length + c.fee p + 0 = _
  rw [Packet.memory_length,Nat.sub_self,Nat.zero_add,Nat.add_zero]

theorem parse_eq (op : opcode (c.atCall p) = 0xf1) :
    parse ((image p)[c.pc]?.getD 0) (c.atCall p).cpu.stack = .call (c.request p) := by
  unfold opcode at op
  change ((image p)[c.pc]?.getD 0).toNat = 0xf1 at op
  unfold parse; rw [op]
  have addr : Fin.ofNat (2^160) c.target.val = c.target :=
    Fin.ext (Nat.mod_eq_of_lt c.target.isLt)
  change Parsed.call ⟨.call 0,Fin.ofNat _ c.target.val,p.env.gas,28,c.packet.size,0,32,c.rest⟩ = _
  rw [addr]; rfl

theorem begin (op : opcode (c.atCall p) = 0xf1) :
    beginCall (c.atCall p) =
      if p.env.gas < c.fee p then .exception
      else if p.journal.depth + 1 > 1024 then .refused (c.refused p)
      else .entered (c.ticket p) := by
  have parsed :
      parse (((c.atCall p).journal.ledger.code (c.atCall p).env.codeAt)[(c.atCall p).cpu.pc]?.getD 0)
        (c.atCall p).cpu.stack = .call (c.request p) := c.parse_eq p op
  simp only [beginCall,parsed,invoke,c.overhead_eq p,c.memory p]
  have saved : EVM.slice (c.atCall p).cpu.memory 0 128 = c.packet.memory := c.pad
  rw [saved]
  have child_eq : (c.atCall p).env.child (c.request p).kind (c.request p).target
      (EVM.slice c.packet.memory (c.request p).inOffset (c.request p).inSize)
      (forwarded ((c.atCall p).env.gas - c.fee p) (c.request p).requested + stipend (c.request p)) =
      some (c.child p) := by
    simp [atCall,Frame.child,request,stipend,Message.transfer]
    rfl
  simp only [child_eq,show (c.request p).transfer = 0 from rfl,Nat.not_lt_zero,or_false]
  rfl

theorem forwarded_exact : c.offer p = c.budget p - c.budget p / 64 := by
  unfold offer forwarded
  have bound : c.budget p ≤ p.env.gas := Nat.sub_le _ _
  omega

theorem entry : (c.ticket p).entry =
    {p.journal.touch c.target with depth := p.journal.depth+1} := by
  simp [ticket,paused,Ticket.entry,request,Message.transfer,Ledger.transfer,Journal.touch]

end Site
end FormalEVM.V1

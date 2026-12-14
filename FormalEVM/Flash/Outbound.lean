import FormalEVM.Flash.Response
import FormalEVM.Flash.Memory
import FormalEVM.Proof.MemOps

namespace FormalEVM.Flash
open World World.Execution World.Calls
set_option maxRecDepth 12000
set_option maxHeartbeats 500000

/-- The four loan sites use a two- or one-argument call, no ETH, and
    one output word at offset zero. Caller-owned words after that word
    remain intact across recursive execution. -/
structure Outbound where
  site : Site
  target : Address
  selector : Nat
  x : Nat
  y : Nat
  tail : List Nat

namespace Outbound
variable (c : Outbound) (p : Process)

def memory := scratch (c.selector :: c.x :: c.y :: c.tail)
def size := if c.site.boolean then 68 else 36
def input := EVM.slice c.memory 28 c.size
def kind := if c.site.boolean then Kind.call 0 else .staticCall
def fee := if p.journal.warm c.target then 100 else 2600
def budget := p.env.gas - c.fee p
def offer := forwarded (c.budget p) p.env.gas

def stack :=
  if c.site.boolean then [c.target.val,0,28,68,0,32]
  else [c.target.val,28,36,0,32]

def gasFrame : EVM.Frame := ⟨c.site.pc-1,c.stack,c.memory⟩

def atCall : Process :=
  {p with cpu := ⟨c.site.pc,p.env.gas :: c.stack,c.memory⟩}

def request : Message :=
  ⟨c.kind,c.target,p.env.gas,28,c.size,0,32,[]⟩

def child : Frame :=
  ⟨c.target,c.target,p.env.owner,0,c.input,c.offer p,if c.site.boolean then p.env.readOnly else true⟩

def paused : Process :=
  {env := {p.env with gas := c.budget p - c.offer p}, cpu := ⟨c.site.pc+1,[],c.memory⟩,
   journal := p.journal.touch c.target, observations := p.observations}

def ticket : Call := ⟨c.paused p,c.request p,c.child p⟩
def refused := finishCall (c.ticket p) ⟨(c.paused p).journal,.refused,c.offer p,[]⟩

theorem length : c.memory.length = (c.tail.length+3)*32 := by simp [memory]

theorem sized : (c.request p).memorySize c.memory = c.memory.length := by
  rw [Message.memorySize,c.length]
  unfold request endOf size EVM.words
  dsimp only
  cases c.site.boolean <;> simp <;> omega

theorem noPayment : (c.request p).transfer = 0 := by
  unfold request kind
  split <;> rfl

theorem total : overhead (c.atCall p) (c.request p) = c.fee p := by
  change EVM.memCost ((c.request p).memorySize c.memory) - EVM.memCost c.memory.length +
    c.fee p + (if (c.request p).transfer = 0 then 0 else _) = _
  rw [c.sized,c.noPayment,ite_eq_left rfl,Nat.sub_self,Nat.zero_add,Nat.add_zero]

theorem parse_eq (op : opcode (c.atCall p) = if c.site.boolean then 0xf1 else 0xfa) :
    parse ((image p)[c.site.pc]?.getD 0) (c.atCall p).cpu.stack = .call (c.request p) := by
  change ((image p)[c.site.pc]?.getD 0).toNat = _ at op
  have addr : Fin.ofNat (2^160) c.target.val = c.target :=
    Fin.ext (Nat.mod_eq_of_lt c.target.isLt)
  simp only [parse,op,atCall,stack,request,kind,size]
  cases c.site.boolean <;> simp [addr]

theorem tag (installed : image p = code) :
    opcode (c.atCall p) = if c.site.boolean then 0xf1 else 0xfa := by
  change ((image p)[c.site.pc]?.getD 0).toNat = _
  rw [installed]
  cases c.site <;> rfl

theorem gas (installed : image p = code)
    (cpu : p.cpu = c.gasFrame) :
    Straight p 2 (c.atCall {p with env := {p.env with gas := p.env.gas-2}}) := by
  have op : opcode p = 0x5a := by
    rw [opcode,installed,cpu]
    unfold gasFrame
    cases c.site <;> rfl
  have h := step_gas op
  rw [cpu] at h
  have succ : c.site.pc-1+1 = c.site.pc := by cases c.site <;> rfl
  simp only [gasFrame,succ] at h
  exact .single h (by decide) (by unfold stack; split <;> simp)

theorem entry : (c.ticket p).entry = {p.journal.touch c.target with depth := p.journal.depth+1} := by
  change {p.journal.touch c.target with
    ledger := p.journal.ledger.transfer p.env.owner c.target (c.request p).transfer,
    depth := p.journal.depth+1} = _
  rw [c.noPayment,Ledger.transfer,ite_eq_left (.inl rfl)]; rfl

theorem begin (installed : image p = code) :
    beginCall (c.atCall p) =
      if p.env.gas < c.fee p then .exception
      else if p.journal.depth+1 > 1024 then .refused (c.refused p)
      else .entered (c.ticket p) := by
  have parsed :
      parse (((c.atCall p).journal.ledger.code (c.atCall p).env.codeAt)[(c.atCall p).cpu.pc]?.getD 0)
        (c.atCall p).cpu.stack = .call (c.request p) := c.parse_eq p (c.tag p installed)
  have saved : EVM.slice (c.atCall p).cpu.memory 0
      ((c.request p).memorySize (c.atCall p).cpu.memory) = c.memory := by
    change EVM.slice c.memory 0 ((c.request p).memorySize c.memory) = _
    rw [c.sized,EVM.sliceTaken (by omega),List.drop_zero,List.take_length]
  have frame : (c.atCall p).env.child (c.request p).kind (c.request p).target
      (EVM.slice c.memory (c.request p).inOffset (c.request p).inSize)
      (forwarded ((c.atCall p).env.gas - c.fee p) (c.request p).requested + stipend (c.request p)) =
      some (c.child p) := by
    rw [stipend,c.noPayment,ite_eq_left rfl,Nat.add_zero]
    simp only [request,kind,child,atCall,input,offer,budget]
    cases c.site.boolean <;> simp [Frame.child]
  simp only [beginCall,parsed,invoke,c.total p,saved,frame,c.noPayment,Nat.not_lt_zero,or_false]
  rw [stipend,c.noPayment,ite_eq_left rfl,Nat.add_zero]
  rfl

end Outbound
end FormalEVM.Flash

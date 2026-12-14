import FormalEVM.Stable.Revert
import FormalEVM.V1.Funding

namespace FormalEVM.Stable
open World World.Execution World.Calls
set_option maxRecDepth 12000
set_option maxHeartbeats 600000

/-- A call to the shared transfer subroutine at 529. Four words hold
    calldata. The memory suffix keeps the price computation intact. -/
structure Transfer where
  target : Address
  packet : V1.Packet
  dest : Nat
  stack : List Nat
  scratch : Bytes

namespace Transfer

def site (t : Transfer) : V1.Site := ⟨531,t.target,t.packet,t.dest :: t.stack⟩
def memory (t : Transfer) := t.packet.memory ++ t.scratch
def args (t : Transfer) :=
  t.target.val :: 0 :: 28 :: t.packet.size :: 0 :: 32 :: t.dest :: t.stack
def start (t : Transfer) : EVM.Frame := ⟨529,t.args,t.memory⟩
def done (t : Transfer) : EVM.Frame :=
  ⟨t.dest,t.stack,(EVM.write 32 1 ++ t.packet.tail) ++ t.scratch⟩
def atCall (t : Transfer) (p : Process) : Process :=
  {p with cpu := ⟨531,p.env.gas :: t.args,t.memory⟩}

def ticket (t : Transfer) (p : Process) : Call :=
  {t.site.ticket p with suspended :=
    {t.site.paused p with cpu := ⟨532,t.dest::t.stack,t.memory⟩}}

def refused (t : Transfer) (p : Process) :=
  finishCall (t.ticket p) ⟨(t.site.paused p).journal,.refused,t.site.offer p,[]⟩

structure Valid (t : Transfer) : Prop where
  aligned : t.scratch.length % 32 = 0
  small : t.stack.length ≤ 5
  jump : t.dest ∈ EVM.jumpdests code

variable {t : Transfer} {p q : Process} {k : Token.Scope} {s : DSL.State} {a : Outcome}

theorem Valid.gas (v : t.Valid) (installed : image p = code) (atStart : p.cpu = t.start) :
    Straight p 3 (t.atCall (V1.spend p 3)) := by
  let q := next p 1 ⟨530,t.args,t.memory⟩ p.journal
  have lead : Straight p 1 q := Straight.plain (by
    rw [installed,atStart]
    exact EVM.Path.first (by rfl) (by have := v.small; simp [start,args]; omega) (.refl _))
  have op : opcode q = 0x5a := by
    change ((image p)[530]?.getD 0).toNat = _
    rw [installed]; rfl
  have endGas : p.env.gas - 1 - 2 = p.env.gas - 3 := Nat.sub_sub _ _ _
  have path : Straight q 2 (t.atCall (V1.spend p 3)) := by
    have step := step_gas op
    have h : Straight q 2
        (next q 2 ⟨531,(q.env.gas-2) :: t.args,t.memory⟩ q.journal) :=
      Straight.single step (by decide) (by
        change (t.args.length+1) ≤ 1024
        have := v.small; simp [args]; omega)
    unfold q next at h
    dsimp only at h
    rw [endGas] at h
    exact h
  exact lead.trans path

private theorem size (t : Transfer) : t.packet.size ≤ 100 := by
  unfold V1.Packet.size V1.Packet.method
  split <;> decide

theorem Valid.memSize (v : t.Valid) (p : Process) :
    (t.site.request p).memorySize t.memory = t.memory.length := by
  have aligned := v.aligned
  have small := size t
  change 32 * EVM.words (max t.memory.length (max (endOf 28 t.packet.size) (endOf 0 32))) = _
  simp [EVM.words,endOf,memory]
  split <;> omega

theorem fits (t : Transfer) : 128 ≤ t.memory.length := by simp [memory]

private theorem sameInput (t : Transfer) :
    EVM.slice t.memory 28 t.packet.size = t.packet.input.data := by
  change EVM.slice (t.packet.memory ++ t.scratch) 28 t.packet.size =
    EVM.slice t.packet.memory 28 t.packet.size
  have small := size t
  rw [EVM.slice,List.drop_append_of_le_length (by simp),
    List.take_append_of_le_length (by simp; omega)]
  rfl

theorem Valid.fee (v : t.Valid) (p : Process) :
    overhead (t.atCall p) (t.site.request p) = t.site.fee p := by
  unfold overhead
  have len : (t.site.request p).memorySize (t.atCall p).cpu.memory = t.memory.length := v.memSize p
  rw [len]
  change EVM.memCost t.memory.length - EVM.memCost t.memory.length + t.site.fee p + 0 = _
  rw [Nat.sub_self,Nat.zero_add,Nat.add_zero]

theorem Valid.begin (v : t.Valid) (installed : image p = code) :
    beginCall (t.atCall p) =
      if p.env.gas < t.site.fee p then .exception
      else if p.journal.depth + 1 > 1024 then .refused (t.refused p)
      else .entered (t.ticket p) := by
  have op : opcode (t.site.atCall p) = 0xf1 := by
    change ((image p)[531]?.getD 0).toNat = _
    rw [installed]; rfl
  have parsed :
      parse (((t.atCall p).journal.ledger.code (t.atCall p).env.codeAt)[(t.atCall p).cpu.pc]?.getD 0)
        (t.atCall p).cpu.stack = .call (t.site.request p) := t.site.parse_eq p op
  have len : (t.site.request p).memorySize (t.atCall p).cpu.memory = t.memory.length := v.memSize p
  have saved : EVM.slice (t.atCall p).cpu.memory 0 t.memory.length = t.memory := by
    change EVM.slice t.memory 0 t.memory.length = _
    simp [EVM.slice]
  simp only [beginCall,parsed,invoke,v.fee p,len,saved]
  have child_eq : (t.atCall p).env.child (t.site.request p).kind (t.site.request p).target
      (EVM.slice t.memory (t.site.request p).inOffset (t.site.request p).inSize)
      (forwarded ((t.atCall p).env.gas - t.site.fee p) (t.site.request p).requested +
        stipend (t.site.request p)) = some (t.site.child p) := by
    simp [atCall,Frame.child,V1.Site.request,stipend,Message.transfer,site,sameInput]
    rfl
  simp only [child_eq,show (t.site.request p).transfer = 0 from rfl,Nat.not_lt_zero,or_false]
  rfl

private theorem step_call (op : opcode p = 0xf1) :
    step p = match beginCall p with
     | .exception => .halt .exception 0
     | .refused q => .next q
     | .entered t => .enter t
     | .unsupported => .unsupported := by
  unfold opcode at op
  rw [step,EVM.Storage.step,EVM.step]
  dsimp only
  rw [op]
  change extra p = _
  rw [extra]
  dsimp only
  rw [op]
  rfl

private theorem Valid.step (v : t.Valid) (installed : image p = code) :
    step (t.atCall p) =
      if p.env.gas < t.site.fee p then .halt .exception 0
      else if p.journal.depth + 1 > 1024 then .next (t.refused p)
      else .enter (t.ticket p) := by
  rw [step_call,v.begin installed]
  · by_cases low : p.env.gas < t.site.fee p
    · rw [ite_eq_left low,ite_eq_left low]
    · rw [ite_eq_right low,ite_eq_right low]
      by_cases deep : p.journal.depth + 1 > 1024
      · rw [ite_eq_left deep,ite_eq_left deep]
      · rw [ite_eq_right deep,ite_eq_right deep]
  · change ((image p)[531]?.getD 0).toNat = _
    rw [installed]; rfl

theorem Valid.unaffordable (v : t.Valid) (installed : image p = code)
    (low : p.env.gas < t.site.fee p) : V1.Abort (t.atCall p) := by
  have act := v.step installed
  rw [ite_eq_left low] at act
  exact .exception (halt act)

theorem Valid.tooDeep (v : t.Valid) (installed : image p = code)
    (enough : t.site.fee p ≤ p.env.gas)
    (depth : p.journal.depth + 1 > 1024) : Path (t.atCall p) (t.refused p) := by
  have act := v.step installed
  rw [ite_eq_right (Nat.not_lt_of_ge enough),ite_eq_left depth] at act
  apply Path.one act
  change t.site.budget p - t.site.offer p + t.site.offer p < p.env.gas
  rw [t.site.forwarded_exact p]
  have fee : 0 < t.site.fee p := by unfold V1.Site.fee; split <;> decide
  unfold V1.Site.budget
  omega

theorem Valid.executed (v : t.Valid) (installed : image p = code)
    (enough : t.site.fee p ≤ p.env.gas) (depth : p.journal.depth + 1 ≤ 1024)
    (cert : t.site.Enabled k s p) :
    ∃ a, t.site.Result k s p a ∧ Path (t.atCall p) (resume (t.ticket p) a) := by
  have entered : beginCall (t.atCall p) = .entered (t.ticket p) := by
    rw [v.begin installed,ite_eq_right (Nat.not_lt_of_ge enough),ite_eq_right (Nat.not_lt_of_ge depth)]
  obtain ⟨a,info,path⟩ := Token.External.entered entered cert.ready
  refine ⟨a,⟨info,t.packet.amount_args cert.fits,?_⟩,path⟩
  refine info.boolean cert.ready.installed (t.packet.decodes cert.fits) ?_
  change (Token.method t.packet.method).output = .bool
  unfold V1.Packet.method
  split <;> rfl

end Transfer
end FormalEVM.Stable

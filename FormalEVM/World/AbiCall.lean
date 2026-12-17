import FormalEVM.World.StaticRead
import FormalEVM.World.GateTree

/-! Zero-value GAS CALL with a preallocated input and an arbitrary preallocated output window.
The proof makes no assumption on the called code, including its return format.
Child side effects and its real gas consumption are retained exactly. -/
namespace FormalEVM.World.Execution.AbiCall
open Calls
set_option maxRecDepth 8000
set_option maxHeartbeats 620000

abbrev fee := StaticRead.fee
abbrev grant := StaticRead.grant
abbrev entry := StaticRead.entry
abbrev atCall := StaticRead.atCall
abbrev buffer := StaticRead.buffer
abbrev memory := StaticRead.memory
abbrev declined := StaticRead.declined

def child (p : Process) (target : Address) (args : Bytes) : Frame :=
  ⟨target,target,p.env.owner,0,args,grant p target,p.env.readOnly⟩

def request (p : Process) (target : Address) (args : Bytes) (rest : List Nat)
    (off : Nat := 0) (out : Nat := 32) : Message :=
  ⟨(.call 0),target,p.env.gas-2,off,args.length,0,out,rest⟩

def ticket (p : Process) (target : Address) (args : Bytes) (rest : List Nat)
    (off : Nat := 0) (out : Nat := 32) : Call :=
  let paused : Process :=
    {env := {p.env with gas := p.env.gas - fee p target - grant p target}
     cpu := ⟨p.cpu.pc+2,rest,buffer p⟩
     journal := p.journal.touch target
     observations := p.observations}
  ⟨paused,request p target args rest off out,child p target args⟩

def finish (p : Process) (target : Address) (args : Bytes) (rest : List Nat) (a : Outcome) :
    Process :=
  {env := {p.env with gas := p.env.gas - fee p target - grant p target + a.gasLeft}
   cpu := ⟨p.cpu.pc+2,(if a.exit.success then 1 else 0)::rest,memory p a.exit⟩
   journal := {a.finish (p.journal.touch target) with depth := p.journal.depth}
   returnData := data a.exit
   observations := p.observations ++ (⟨(.call 0),child p target args,a.exit,a.gasLeft⟩ :: a.observed)}

structure Site (p : Process) (target : Address) (args : Bytes) (rest : List Nat)
    (off : Nat := 0) (out : Nat := 32) : Prop where
  op : opcode p = 0x5a
  call : (image p)[p.cpu.pc+1]? = some 0xf1
  stack : p.cpu.stack = target.val::0::off::args.length::0::out::rest
  payload : (p.cpu.memory.drop off).take args.length = args
  room : out ≤ p.cpu.memory.length
  width : rest.length ≤ 1017

variable {p : Process} {target : Address} {args : Bytes} {rest : List Nat} {a : Outcome}

theorem metered (ran : run (entry p target) (child p target args) = some a) :
    a.gasLeft ≤ grant p target := Execution.metered ran

theorem exactGas (ran : run (entry p target) (child p target args) = some a) (rest : List Nat) :
    (finish p target args rest a).env.gas =
      p.env.gas - (fee p target + (grant p target - a.gasLeft)) := by
  have charged := metered ran
  have reserved : grant p target ≤ p.env.gas - fee p target := Balance.grant_le p target
  change p.env.gas - fee p target - grant p target + a.gasLeft = _
  omega

theorem keepsCode (ran : run (entry p target) (child p target args) = some a) (rest : List Nat) :
    (finish p target args rest a).journal.ledger.code = p.journal.ledger.code := by
  have kept := watchRun (protect := fun _ _ _ => True) (fun _ _ => trivial) rfl ran
  simp only [finish,Attempt.finish]
  split
  · exact kept.2.2
  · rfl

theorem image_eq (ran : run (entry p target) (child p target args) = some a) (rest : List Nat) :
    image (finish p target args rest a) = image p := by rw [image,keepsCode ran]; rfl

theorem guarded {d : Nat} (gate : Gate.Installed (p.journal.ledger.code p.env.owner) d)
    (busy : Gate.locked p.journal p.env.owner)
    (ran : run (entry p target) (child p target args) = some a) (rest : List Nat) :
    Gate.Intact p.env.owner p.journal.ledger (finish p target args rest a).journal.ledger ∧
    ∀ o ∈ (⟨.call 0,child p target args,a.exit,a.gasLeft⟩ :: a.observed),
      Gate.Blocked p.env.owner o := by
  have covered := Gate.covered (pool := p.env.owner) (d := d) (j := entry p target)
    gate busy (fun h => h) ran
  refine ⟨?_,covered.observations _⟩
  simp only [finish,Attempt.finish]
  split
  · exact covered.intact
  · exact .refl ..

variable {off out : Nat}

theorem Site.window (h : Site p target args rest off out) :
    args.length ≤ p.cpu.memory.length - off := by
  have he := congrArg List.length h.payload
  rw [List.length_take,List.length_drop] at he
  omega

theorem Site.size (h : Site p target args rest off out) :
    (request p target args rest off out).memorySize (atCall p).cpu.memory =
      32 * EVM.words p.cpu.memory.length := by
  have bounded : max (endOf off args.length) out ≤ p.cpu.memory.length := by
    have := h.window
    exact Nat.max_le.mpr ⟨by unfold endOf; split <;> omega,h.room⟩
  have span : endOf 0 out = out := by unfold endOf; split <;> omega
  simp only [Message.memorySize,request,span,
    atCall,StaticRead.atCall,Balance.atCall,next,Nat.max_eq_left bounded]

theorem Site.input (h : Site p target args rest off out) :
    EVM.slice (buffer p) off args.length = args := by
  have fits : args.length ≤ (p.cpu.memory.drop off).length := by simpa using h.window
  simp [EVM.slice,buffer,StaticRead.buffer_eq,List.drop_append,List.take_append_of_le_length fits,h.payload]

theorem Site.reach (h : Site p target args rest off out) (gas : 2 ≤ p.env.gas) :
    step p = .next (atCall p) := by
  have width : ((p.env.gas-2)::p.cpu.stack).length ≤ 1024 := by
    have := h.width
    rw [h.stack]
    simp only [List.length_cons]
    omega
  rw [step_gas h.op,advance,ite_eq_right]
  · rfl
  · change ¬ (p.env.gas < 2 ∨ p.env.gas < 0 ∨ ((p.env.gas-2)::p.cpu.stack).length > 1024)
    omega

theorem Site.dispatch (h : Site p target args rest off out) :
    beginCall (atCall p) =
      if p.env.gas < fee p target then .exception
      else if p.journal.depth + 1 > 1024 then .refused (declined p target rest)
      else .entered (ticket p target args rest off out) := by
  have decoded : beginCall (atCall p) = invoke (atCall p) (request p target args rest off out) := by
    change (match parse ((image p)[p.cpu.pc+1]?.getD 0) ((p.env.gas-2)::p.cpu.stack) with
       | .unsupported => _
       | .underflow => _
       | .call m => _) = _
    rw [h.call,h.stack]
    have addr : Fin.ofNat (2^160) target.val = target := Fin.ext (Nat.mod_eq_of_lt target.isLt)
    change invoke (atCall p) ⟨(.call 0),Fin.ofNat _ target.val,p.env.gas-2,off,args.length,0,out,rest⟩ = _
    rw [addr]
    rfl
  let access := if p.journal.warm target then 100 else 2600
  have priced : overhead (atCall p) (request p target args rest off out) = access := by
    have eq : EVM.memCost (32*EVM.words p.cpu.memory.length) =
        EVM.memCost (atCall p).cpu.memory.length := by
      change EVM.memCost _ = EVM.memCost p.cpu.memory.length
      have round (x : Nat) : EVM.words (32 * x) = x := by unfold EVM.words; omega
      simp only [EVM.memCost,round]
    simp only [overhead,h.size,eq,Nat.sub_self,Nat.zero_add]
    rfl
  have paid : (atCall p).env.gas - access = p.env.gas - fee p target := by
    change p.env.gas - 2 - access = _
    rw [Nat.sub_sub]; rfl
  have low : (atCall p).env.gas < access ↔ p.env.gas < fee p target := by
    change p.env.gas - 2 < access ↔ p.env.gas < 2+access
    have positive : 0 < access := by unfold access; split <;> decide
    omega
  have query : EVM.slice (EVM.slice (atCall p).cpu.memory 0 (32 * EVM.words p.cpu.memory.length))
      (request p target args rest off out).inOffset (request p target args rest off out).inSize = args := h.input
  rw [decoded,invoke,priced,h.size,paid]
  simp only [low]
  split
  · rfl
  rw [query]
  have enter : (atCall p).env.child (request p target args rest off out).kind
      (request p target args rest off out).target args
      (forwarded (p.env.gas - fee p target) (request p target args rest off out).requested +
        stipend (request p target args rest off out)) = some (child p target args) := by
    simp [Frame.child,child,atCall,StaticRead.atCall,Balance.atCall,next,request,stipend,
      Message.transfer,grant,StaticRead.grant,Balance.grant]
  rw [enter]
  have refused : finishCall (ticket p target args rest off out) (Balance.stop p target) =
      declined p target rest := by
    simp only [finishCall,ticket,Balance.stop,List.append_nil,show data .refused = [] from rfl,List.take_nil]
    have safe : grant p target ≤ p.env.gas - fee p target := Balance.grant_le p target
    rw [Nat.sub_add_cancel safe]; rfl
  change (if p.journal.depth + 1 > 1024 ∨ p.journal.ledger.balance p.env.owner < 0 then
    Begin.refused (finishCall (ticket p target args rest off out) (Balance.stop p target))
    else Begin.entered (ticket p target args rest off out)) = _
  simp only [Nat.not_lt_zero,or_false,refused]

theorem ticket_entry (p : Process) (target : Address) (args : Bytes) (rest : List Nat) :
    (ticket p target args rest off).entry = entry p target := by
  simp [Ticket.entry,ticket,request,entry,StaticRead.entry,Balance.entry,Ledger.transfer,Message.transfer,Journal.touch]

theorem resumed (p : Process) (target : Address) (args : Bytes) (rest : List Nat) (a : Outcome) :
    resume (ticket p target args rest off) a = finish p target args rest a := rfl

theorem Site.opcode (h : Site p target args rest off out) :
    step (atCall p) = if p.env.gas < fee p target then .halt .exception 0
      else if p.journal.depth + 1 > 1024 then .next (declined p target rest)
      else .enter (ticket p target args rest off out) := by
  have tag : ((image (atCall p))[(atCall p).cpu.pc]?.getD 0).toNat = 0xf1 := by
    change ((image p)[p.cpu.pc+1]?.getD 0).toNat = 0xf1
    rw [h.call]
    rfl
  rw [step,EVM.Storage.step,EVM.step]
  dsimp only
  rw [tag]
  change extra (atCall p) = _
  rw [extra]
  dsimp only
  rw [tag,h.dispatch]
  by_cases low : p.env.gas < fee p target
  · rw [ite_eq_left low,ite_eq_left low]; rfl
  rw [ite_eq_right low,ite_eq_right low]
  by_cases deep : p.journal.depth + 1 > 1024
  · rw [ite_eq_left deep,ite_eq_left deep]; rfl
  · rw [ite_eq_right deep,ite_eq_right deep]; rfl

theorem Site.low (h : Site p target args rest off) (low : p.env.gas < fee p target) (j : State) :
    eval j p = some ⟨j,.exception,0,p.observations⟩ := by
  by_cases paid : p.env.gas < 2
  · exact short (step_gas h.op) paid j
  rw [eval_next (h.reach (Nat.le_of_not_lt paid))]
  have stopped : step (atCall p) = .halt .exception 0 := by rw [h.opcode,ite_eq_left low]
  exact halt stopped j

theorem Site.refusal (h : Site p target args rest off) (paid : fee p target ≤ p.env.gas)
    (depth : p.journal.depth+1 > 1024) (j : State) :
    eval j p = eval j (declined p target rest) := by
  rw [eval_next (h.reach (Nat.le_trans (Nat.le_of_lt (Balance.fee_pos p target)) paid))]
  apply eval_next
  rw [h.opcode,ite_eq_right (Nat.not_lt_of_ge paid),ite_eq_left depth]

theorem Site.entered (h : Site p target args rest off) (paid : fee p target ≤ p.env.gas)
    (depth : p.journal.depth+1 ≤ 1024) (j : State) :
    eval j p = (run (entry p target) (child p target args)).bind
      (fun a => eval j (finish p target args rest a)) := by
  have go : beginCall (atCall p) = .entered (ticket p target args rest off) := by
    rw [h.dispatch,ite_eq_right (Nat.not_lt_of_ge paid),ite_eq_right (Nat.not_lt_of_ge depth)]
  rw [eval_next (h.reach (Nat.le_trans (Nat.le_of_lt (Balance.fee_pos p target)) paid)),eval_enter go,ticket_entry]
  rfl

theorem Site.execute (h : Site p target args rest off) (j : State) :
    eval j p = if p.env.gas < fee p target then some ⟨j,.exception,0,p.observations⟩
      else if p.journal.depth+1 > 1024 then eval j (declined p target rest)
      else (run (entry p target) (child p target args)).bind (fun a => eval j (finish p target args rest a)) := by
  split
  · exact h.low (by assumption) j
  next paid =>
    split
    · exact h.refusal (Nat.le_of_not_lt paid) (by assumption) j
    · exact h.entered (Nat.le_of_not_lt paid) (Nat.le_of_not_lt (by assumption)) j

end FormalEVM.World.Execution.AbiCall

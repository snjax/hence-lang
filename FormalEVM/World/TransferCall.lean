import FormalEVM.World.Transfer
import FormalEVM.World.Fuel

/-! From GAS to the first instruction following CALL. The equality
    includes unsupported code, depth refusal, REVERT and exceptional halts. -/
namespace FormalEVM.World.Execution.Transfer
open Calls
set_option maxRecDepth 8000
set_option maxHeartbeats 680000

private def request (p : Process) (token : Address) (r : Request) (rest : List Nat) : Message :=
  ⟨.call 0,token,p.env.gas-2,0,r.size,0,32,rest⟩

def ticket (p : Process) (token : Address) (r : Request) (rest : List Nat) : Call :=
  let paused : Process :=
    { env := {p.env with gas := p.env.gas - fee p token - grant p token}
      cpu := ⟨p.cpu.pc+2,rest,buffer p⟩
      journal := p.journal.touch token
      observations := p.observations }
  ⟨paused,request p token r rest,child p token r⟩

variable {p : Process} {token : Address} {r : Request} {rest : List Nat} {a : Outcome}

theorem ticket_entry (p : Process) (token : Address) (r : Request) (rest : List Nat) :
    (ticket p token r rest).entry = entry p token := by
  simp [Ticket.entry,ticket,request,entry,Balance.entry,Ledger.transfer,Message.transfer,Journal.touch]

theorem resumed (p : Process) (token : Address) (r : Request) (rest : List Nat) (a : Outcome) :
    resume (ticket p token r rest) a = finish p token r rest a := rfl

theorem Site.room (h : Site p token r rest) : r.size ≤ p.cpu.memory.length := by
  obtain ⟨tail,mem⟩ := h.memory
  rw [mem,List.length_append,Request.bytes_length]
  omega

private theorem Site.size (h : Site p token r rest) :
    (request p token r rest).memorySize (atCall p).cpu.memory = 32 * EVM.words p.cpu.memory.length := by
  change 32 * EVM.words (max p.cpu.memory.length (max (endOf 0 r.size) (endOf 0 32))) = _
  have wide : 32 ≤ r.size := by cases r <;> simp [Request.size]
  simp [endOf,show r.size ≠ 0 by omega,Nat.max_eq_left h.room,Nat.max_eq_left wide]

theorem Site.payload (h : Site p token r rest) :
    EVM.slice (buffer p) 0 r.size = r.bytes := by
  have padded : p.cpu.memory.length ≤ 32 * EVM.words p.cpu.memory.length := by
    unfold EVM.words; omega
  obtain ⟨tail,mem⟩ := h.memory
  have take : (buffer p).take r.size = r.bytes := by
    rw [buffer,EVM.slice,List.drop_zero,List.take_of_length_le padded,mem,List.append_assoc,
      ← r.bytes_length,List.take_left]
  rw [EVM.slice,List.drop_zero,take,Request.bytes_length]
  simp

theorem Site.reach (h : Site p token r rest) (gas : 2 ≤ p.env.gas) :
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

theorem Site.dispatch (h : Site p token r rest) :
    beginCall (atCall p) =
      if p.env.gas < fee p token then .exception
      else if p.journal.depth + 1 > 1024 then .refused (declined p token r rest)
      else .entered (ticket p token r rest) := by
  have decoded : beginCall (atCall p) = invoke (atCall p) (request p token r rest) := by
    change (match parse ((image p)[p.cpu.pc+1]?.getD 0) ((p.env.gas-2)::p.cpu.stack) with
       | .unsupported => _
       | .underflow => _
       | .call m => _) = _
    rw [h.call,h.stack]
    have addr : Fin.ofNat (2^160) token.val = token := Fin.ext (Nat.mod_eq_of_lt token.isLt)
    change invoke (atCall p) ⟨.call 0,Fin.ofNat _ token.val,p.env.gas-2,0,r.size,0,32,rest⟩ = _
    rw [addr]
    rfl
  let access := if p.journal.warm token then 100 else 2600
  have priced : overhead (atCall p) (request p token r rest) = access := by
    have unchanged : EVM.memCost (32 * EVM.words p.cpu.memory.length) = EVM.memCost p.cpu.memory.length := by
      unfold EVM.memCost
      rw [show EVM.words (32 * EVM.words p.cpu.memory.length) = EVM.words p.cpu.memory.length by
        unfold EVM.words;omega]
    unfold overhead
    rw [h.size,unchanged]
    change EVM.memCost p.cpu.memory.length - EVM.memCost p.cpu.memory.length + access + 0 = _
    omega
  have paid : (atCall p).env.gas - access = p.env.gas - fee p token := by
    change p.env.gas - 2 - access = _
    rw [Nat.sub_sub]
    rfl
  have low : (atCall p).env.gas < access ↔ p.env.gas < fee p token := by
    change p.env.gas - 2 < access ↔ p.env.gas < 2+access
    have positive : 0 < access := by unfold access; split <;> decide
    omega
  rw [decoded,invoke,priced,h.size,paid]
  simp only [low]
  split
  · rfl
  have args : EVM.slice (EVM.slice (atCall p).cpu.memory 0 (32 * EVM.words p.cpu.memory.length))
      (request p token r rest).inOffset (request p token r rest).inSize = r.bytes := h.payload
  rw [args]
  have enter : (atCall p).env.child (request p token r rest).kind (request p token r rest).target
      r.bytes (forwarded (p.env.gas - fee p token) (request p token r rest).requested +
        stipend (request p token r rest)) = some (child p token r) := by
    simp [Frame.child,child,atCall,Balance.atCall,next,request,stipend,Message.transfer,grant,Balance.grant]
  rw [enter]
  have refused : finishCall (ticket p token r rest) (stop p token) = declined p token r rest := by
    simp only [finishCall,ticket,stop,Balance.stop,List.append_nil]
    rfl
  change (if p.journal.depth + 1 > 1024 ∨ p.journal.ledger.balance p.env.owner < 0 then
    Begin.refused (finishCall (ticket p token r rest) (stop p token)) else Begin.entered (ticket p token r rest)) = _
  simp only [Nat.not_lt_zero,or_false,refused]

theorem Site.opcode (h : Site p token r rest) :
    step (atCall p) = if p.env.gas < fee p token then .halt .exception 0
      else if p.journal.depth + 1 > 1024 then .next (declined p token r rest)
      else .enter (ticket p token r rest) := by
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
  by_cases low : p.env.gas < fee p token
  · rw [ite_eq_left low,ite_eq_left low]; rfl
  rw [ite_eq_right low,ite_eq_right low]
  by_cases deep : p.journal.depth + 1 > 1024
  · rw [ite_eq_left deep,ite_eq_left deep]; rfl
  · rw [ite_eq_right deep,ite_eq_right deep]; rfl

theorem Site.low (h : Site p token r rest) (low : p.env.gas < fee p token) (j : State) :
    eval j p = some ⟨j,.exception,0,p.observations⟩ := by
  by_cases paid : p.env.gas < 2
  · exact short (step_gas h.op) paid j
  rw [eval_next (h.reach (Nat.le_of_not_lt paid))]
  have stopped : step (atCall p) = .halt .exception 0 := by rw [h.opcode,ite_eq_left low]
  exact halt stopped j

theorem Site.refusal (h : Site p token r rest) (paid : fee p token ≤ p.env.gas)
    (depth : p.journal.depth+1 > 1024) (j : State) :
    eval j p = eval j (declined p token r rest) := by
  rw [eval_next (h.reach (Nat.le_trans (Nat.le_of_lt (Balance.fee_pos p token)) paid))]
  apply eval_next
  rw [h.opcode,ite_eq_right (Nat.not_lt_of_ge paid),ite_eq_left depth]

theorem Site.deep (h : Site p token r rest) (paid : fee p token ≤ p.env.gas)
    (depth : p.journal.depth+1 > 1024) : Path p (declined p token r rest) :=
  fun j _ tail => (h.refusal paid depth j).trans tail

theorem Site.entered (h : Site p token r rest) (paid : fee p token ≤ p.env.gas)
    (depth : p.journal.depth+1 ≤ 1024) (j : State) :
    eval j p = (run (entry p token) (child p token r)).bind
      (fun a => eval j (finish p token r rest a)) := by
  have go : beginCall (atCall p) = .entered (ticket p token r rest) := by
    rw [h.dispatch,ite_eq_right (Nat.not_lt_of_ge paid),ite_eq_right (Nat.not_lt_of_ge depth)]
  rw [eval_next (h.reach (Nat.le_trans (Nat.le_of_lt (Balance.fee_pos p token)) paid)),eval_enter go,ticket_entry]
  rfl

theorem Site.received (h : Site p token r rest) (paid : fee p token ≤ p.env.gas)
    (depth : p.journal.depth+1 ≤ 1024)
    (ran : run (entry p token) (child p token r) = some a) (j : State) :
    eval j p = eval j (finish p token r rest a) := by
  rw [h.entered paid depth,ran]
  rfl

theorem Site.returned (h : Site p token r rest) (paid : fee p token ≤ p.env.gas)
    (depth : p.journal.depth+1 ≤ 1024)
    (ran : run (entry p token) (child p token r) = some a) : Path p (finish p token r rest a) :=
  fun j _ tail => (h.received paid depth ran j).trans tail

theorem Site.unsupported (h : Site p token r rest) (paid : fee p token ≤ p.env.gas)
    (depth : p.journal.depth+1 ≤ 1024)
    (absent : run (entry p token) (child p token r) = none) (j : State) :
    eval j p = none := by
  rw [h.entered paid depth,absent]
  rfl

theorem Site.run_none {j : State} {f : Frame} (h : Site p token r rest)
    (reached : eval j (start j f) = eval j p) (paid : fee p token ≤ p.env.gas)
    (depth : p.journal.depth+1 ≤ 1024)
    (absent : run (entry p token) (child p token r) = none) :
    run j f = none := by
  rw [run]
  split
  · rfl
  · exact reached.trans (h.unsupported paid depth absent j)

theorem Site.execute (h : Site p token r rest) (j : State) :
    eval j p = if p.env.gas < fee p token then some ⟨j,.exception,0,p.observations⟩
      else if p.journal.depth+1 > 1024 then eval j (declined p token r rest)
      else (run (entry p token) (child p token r)).bind (fun a => eval j (finish p token r rest a)) := by
  split
  · exact h.low (by assumption) j
  next paid =>
    split
    · exact h.refusal (Nat.le_of_not_lt paid) (by assumption) j
    · exact h.entered (Nat.le_of_not_lt paid) (Nat.le_of_not_lt (by assumption)) j

theorem Site.sent {i : DSL.Interaction} {ctx : DSL.Context} (h : Site p token r rest)
    (paid : fee p token ≤ p.env.gas) (depth : p.journal.depth+1 ≤ 1024)
    (caller : ctx.sender = p.env.sender.val) (mode : ctx.static = p.env.readOnly)
    (method : i.method = r.signature) (target : i.target.eval ctx = some token.val)
    (args : DSL.wireArgs ctx i.method.inputs i.args = some r.args) :
    Sent (atCall p) (ticket p token r rest) i ctx := by
  refine ⟨?_,caller,mode,?_⟩
  · rw [h.dispatch,ite_eq_right (Nat.not_lt_of_ge paid),ite_eq_right (Nat.not_lt_of_ge depth)]
  · have payload : (ticket p token r rest).payload (atCall p) = r.bytes := by
      unfold Ticket.payload
      rw [show (ticket p token r rest).msg = request p token r rest from rfl,h.size]
      exact h.payload
    rw [payload]
    exact Request.encoded h.fit method target args

theorem response (p : Process) (token : Address) (r : Request) (rest : List Nat) (a : Outcome) :
    reply .bool (finish p token r rest a) = (Wire.decode .bool a.exit).reply := by
  cases a with | mk _ e _ _ => cases e <;> rfl

/-- Exact replay of the actual response at the declared interaction.
    The CPU never gets to supply different ABI arguments on the way back. -/
theorem replay {i : DSL.Interaction} {ctx : DSL.Context} {p : Process} {token : Address}
    {r : Request} {rest : List Nat} (method : i.method = r.signature)
    (target : i.target.eval ctx = some token.val)
    (args : DSL.wireArgs ctx i.method.inputs i.args = some r.args)
    (a : Outcome) (dsl : DSL.Frame) :
    let answer := reply .bool (finish p token r rest a)
    ({dsl with pending := answer :: dsl.pending}).interact ctx i =
      some (Wire.resume dsl i token.val r.args answer) := by
  have toAddress : i.target.output .address ctx = some token.val := by
    simp [DSL.Expr.output,target,DSL.Ty.fits,token.isLt]
  have ty : i.method.output = .bool := by rw [method]; cases r <;> rfl
  dsimp only
  rw [response]
  cases hr : (Wire.decode .bool a.exit).reply with
  | returned n => simp [DSL.Frame.interact,toAddress,args,ty,Wire.reply_fits hr,Wire.resume]
  | _ => simp [DSL.Frame.interact,toAddress,args]; rfl

end FormalEVM.World.Execution.Transfer

import FormalEVM.World.Balance
import FormalEVM.World.Fuel

/-! From GAS to the first instruction following STATICCALL. The equality
    includes unsupported code, depth refusal, REVERT and exceptional halts. -/
namespace FormalEVM.World.Execution.Balance
open Calls
set_option maxRecDepth 8000
set_option maxHeartbeats 680000

def atCall (p : Process) : Process :=
  next p 2 ⟨p.cpu.pc+1,(p.env.gas-2)::p.cpu.stack,p.cpu.memory⟩ p.journal

private def request (p : Process) (token : Address) (rest : List Nat) : Message :=
  ⟨.staticCall,token,p.env.gas-2,0,36,0,32,rest⟩

def ticket (p : Process) (token : Address) (rest : List Nat) : Call :=
  let paused : Process :=
    { env := {p.env with gas := p.env.gas - fee p token - grant p token}
      cpu := ⟨p.cpu.pc+2,rest,buffer p.env.owner⟩
      journal := p.journal.touch token
      observations := p.observations }
  ⟨paused,request p token rest,child p token⟩

variable {p : Process} {token : Address} {rest : List Nat} {a : Outcome}

theorem ticket_entry (p : Process) (token : Address) (rest : List Nat) :
    (ticket p token rest).entry = entry p token := by
  simp [Ticket.entry,ticket,request,entry,Ledger.transfer,Message.transfer,Journal.touch]

theorem resumed (p : Process) (token : Address) (rest : List Nat) (a : Outcome) :
    resume (ticket p token rest) a = finish p token rest a := rfl

private theorem expanded (self : Address) :
    EVM.slice (query self) 0 64 = buffer self := by
  rw [EVM.slice,List.drop_zero,List.take_of_length_le (by rw [query_length];decide)]
  rw [query_length]
  rfl

private theorem payload (self : Address) :
    EVM.slice (buffer self) 0 36 = query self := by
  have take : (buffer self).take 36 = query self := by
    rw [buffer,← query_length self,List.take_left]
  rw [EVM.slice,List.drop_zero,take,query_length]
  simp

theorem Site.reach (h : Site p token rest) (gas : 2 ≤ p.env.gas) :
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

theorem Site.dispatch (h : Site p token rest) :
    beginCall (atCall p) =
      if p.env.gas < fee p token then .exception
      else if p.journal.depth + 1 > 1024 then .refused (declined p token rest)
      else .entered (ticket p token rest) := by
  have decoded : beginCall (atCall p) = invoke (atCall p) (request p token rest) := by
    change (match parse ((image p)[p.cpu.pc+1]?.getD 0) ((p.env.gas-2)::p.cpu.stack) with
       | .unsupported => _
       | .underflow => _
       | .call m => _) = _
    rw [h.call,h.stack]
    have addr : Fin.ofNat (2^160) token.val = token := Fin.ext (Nat.mod_eq_of_lt token.isLt)
    change invoke (atCall p) ⟨.staticCall,Fin.ofNat _ token.val,p.env.gas-2,0,36,0,32,rest⟩ = _
    rw [addr]
    rfl
  have mem : (atCall p).cpu.memory = query p.env.owner := h.memory
  have size : (request p token rest).memorySize (atCall p).cpu.memory = 64 := by
    rw [Message.memorySize,mem,query_length]
    dsimp only [request]; decide
  let access := if p.journal.warm token then 100 else 2600
  have priced : overhead (atCall p) (request p token rest) = access := by
    unfold overhead
    rw [size,mem,query_length]
    change 0 + access + 0 = _
    omega
  have paid : (atCall p).env.gas - access = p.env.gas - fee p token := by
    change p.env.gas - 2 - access = _
    rw [Nat.sub_sub]
    rfl
  have low : (atCall p).env.gas < access ↔ p.env.gas < fee p token := by
    change p.env.gas - 2 < access ↔ p.env.gas < 2+access
    have positive : 0 < access := by unfold access; split <;> decide
    omega
  rw [decoded,invoke,priced,size,paid]
  simp only [low]
  split
  · rfl
  rw [mem,expanded]
  have data : EVM.slice (buffer p.env.owner)
      (request p token rest).inOffset (request p token rest).inSize = query p.env.owner :=
    payload p.env.owner
  rw [data]
  have refused : finishCall (ticket p token rest) (stop p token) = declined p token rest := by
    simp only [finishCall,ticket,stop,List.append_nil]
    rfl
  change (if p.journal.depth + 1 > 1024 ∨ p.journal.ledger.balance p.env.owner < 0 then
    Begin.refused (finishCall (ticket p token rest) (stop p token)) else Begin.entered (ticket p token rest)) = _
  simp only [Nat.not_lt_zero,or_false,refused]

theorem Site.opcode (h : Site p token rest) :
    step (atCall p) = if p.env.gas < fee p token then .halt .exception 0
      else if p.journal.depth + 1 > 1024 then .next (declined p token rest)
      else .enter (ticket p token rest) := by
  have tag : ((image (atCall p))[(atCall p).cpu.pc]?.getD 0).toNat = 0xfa := by
    change ((image p)[p.cpu.pc+1]?.getD 0).toNat = 0xfa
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

theorem Site.low (h : Site p token rest) (low : p.env.gas < fee p token) (j : State) :
    eval j p = some ⟨j,.exception,0,p.observations⟩ := by
  by_cases paid : p.env.gas < 2
  · exact short (step_gas h.op) paid j
  rw [eval_next (h.reach (Nat.le_of_not_lt paid))]
  have stopped : step (atCall p) = .halt .exception 0 := by rw [h.opcode,ite_eq_left low]
  exact halt stopped j

theorem Site.refusal (h : Site p token rest) (paid : fee p token ≤ p.env.gas)
    (depth : p.journal.depth+1 > 1024) (j : State) :
    eval j p = eval j (declined p token rest) := by
  rw [eval_next (h.reach (Nat.le_trans (Nat.le_of_lt (fee_pos p token)) paid))]
  apply eval_next
  rw [h.opcode,ite_eq_right (Nat.not_lt_of_ge paid),ite_eq_left depth]

theorem Site.deep (h : Site p token rest) (paid : fee p token ≤ p.env.gas)
    (depth : p.journal.depth+1 > 1024) : Path p (declined p token rest) :=
  fun j _ tail => (h.refusal paid depth j).trans tail

theorem Site.entered (h : Site p token rest) (paid : fee p token ≤ p.env.gas)
    (depth : p.journal.depth+1 ≤ 1024) (j : State) :
    eval j p = (run (entry p token) (child p token)).bind
      (fun a => eval j (finish p token rest a)) := by
  have go : beginCall (atCall p) = .entered (ticket p token rest) := by
    rw [h.dispatch,ite_eq_right (Nat.not_lt_of_ge paid),ite_eq_right (Nat.not_lt_of_ge depth)]
  rw [eval_next (h.reach (Nat.le_trans (Nat.le_of_lt (fee_pos p token)) paid)),eval_enter go,ticket_entry]
  rfl

theorem Site.received (h : Site p token rest) (paid : fee p token ≤ p.env.gas)
    (depth : p.journal.depth+1 ≤ 1024)
    (ran : run (entry p token) (child p token) = some a) (j : State) :
    eval j p = eval j (finish p token rest a) := by
  rw [h.entered paid depth,ran]
  rfl

theorem Site.returned (h : Site p token rest) (paid : fee p token ≤ p.env.gas)
    (depth : p.journal.depth+1 ≤ 1024)
    (ran : run (entry p token) (child p token) = some a) : Path p (finish p token rest a) :=
  fun j _ tail => (h.received paid depth ran j).trans tail

theorem Site.unsupported (h : Site p token rest) (paid : fee p token ≤ p.env.gas)
    (depth : p.journal.depth+1 ≤ 1024)
    (absent : run (entry p token) (child p token) = none) (j : State) :
    eval j p = none := by
  rw [h.entered paid depth,absent]
  rfl

theorem Site.run_none {j : State} {f : Frame} (h : Site p token rest)
    (reached : eval j (start j f) = eval j p) (paid : fee p token ≤ p.env.gas)
    (depth : p.journal.depth+1 ≤ 1024)
    (absent : run (entry p token) (child p token) = none) :
    run j f = none := by
  rw [run]
  split
  · rfl
  · exact reached.trans (h.unsupported paid depth absent j)

theorem Site.execute (h : Site p token rest) (j : State) :
    eval j p = if p.env.gas < fee p token then some ⟨j,.exception,0,p.observations⟩
      else if p.journal.depth+1 > 1024 then eval j (declined p token rest)
      else (run (entry p token) (child p token)).bind (fun a => eval j (finish p token rest a)) := by
  split
  · exact h.low (by assumption) j
  next paid =>
    split
    · exact h.refusal (Nat.le_of_not_lt paid) (by assumption) j
    · exact h.entered (Nat.le_of_not_lt paid) (Nat.le_of_not_lt (by assumption)) j

end FormalEVM.World.Execution.Balance

import FormalEVM.World.StaticRead
import FormalEVM.World.Send
import FormalEVM.World.LogHistory

/-! A GAS CALL site forwarding a payment to an arbitrary ABI peer, e.g.
    ethToTokenTransferInput or ethToTokenTransferOutput (100-byte requests).
    A normal return is not evidence of any particular effect by that peer. -/
namespace FormalEVM.World.Execution.PeerCall
open Calls
set_option maxRecDepth 8000
set_option maxHeartbeats 700000

abbrev atCall := Balance.atCall
abbrev entry := Send.entry
abbrev denied := Send.denied
abbrev memory := StaticRead.memory
abbrev buffer := StaticRead.buffer

def fee (p : Process) (target : Address) (value : Nat) := 2 + Send.fee p target value

def reserve (p : Process) (target : Address) (value : Nat) :=
  forwarded (p.env.gas - fee p target value) (p.env.gas - 2)

def grant (p : Process) (target : Address) (value : Nat) :=
  reserve p target value + Send.grant value

abbrev invalid (p : Process) (target : Address) (value : Nat) :=
  p.env.gas < fee p target value ∨ (p.env.readOnly = true ∧ value ≠ 0)

def child (p : Process) (target : Address) (value : Nat) (args : Bytes) : Frame :=
  ⟨target,target,p.env.owner,value,args,grant p target value,p.env.readOnly⟩

def request (p : Process) (target : Address) (value : Nat) (args : Bytes) (rest : List Nat) : Message :=
  ⟨.call value,target,p.env.gas-2,0,args.length,0,32,rest⟩

def ticket (p : Process) (target : Address) (value : Nat) (args : Bytes) (rest : List Nat) : Call :=
  let paused : Process :=
    {env := {p.env with gas := p.env.gas - fee p target value - reserve p target value}
     cpu := ⟨p.cpu.pc+2,rest,buffer p⟩
     journal := p.journal.touch target
     observations := p.observations}
  ⟨paused,request p target value args rest,child p target value args⟩

def finish (p : Process) (target : Address) (value : Nat) (args : Bytes) (rest : List Nat)
    (a : Outcome) : Process :=
  {env := {p.env with gas := p.env.gas - fee p target value - reserve p target value + a.gasLeft}
   cpu := ⟨p.cpu.pc+2,(if a.exit.success then 1 else 0)::rest,memory p a.exit⟩
   journal := {a.finish (p.journal.touch target) with depth := p.journal.depth}
   returnData := data a.exit
   observations := p.observations ++ (⟨.call value,child p target value args,a.exit,a.gasLeft⟩ :: a.observed)}

/-- On insufficient balance or depth the parent gets its reserve and the
    stipend back. No child or value transfer appears in the history. -/
def declined (p : Process) (target : Address) (value : Nat) (rest : List Nat) : Process :=
  {env := {p.env with gas := p.env.gas - fee p target value + Send.grant value}
   cpu := ⟨p.cpu.pc+2,0::rest,buffer p⟩
   journal := p.journal.touch target
   observations := p.observations}

structure Site (p : Process) (target : Address) (value : Nat) (args : Bytes) (rest : List Nat) : Prop where
  op : opcode p = 0x5a
  call : (image p)[p.cpu.pc+1]? = some 0xf1
  stack : p.cpu.stack = target.val::value::0::args.length::0::32::rest
  payload : p.cpu.memory.take args.length = args
  room : 32 ≤ p.cpu.memory.length
  width : rest.length ≤ 1017

variable {p : Process} {target : Address} {value : Nat} {args : Bytes} {rest : List Nat} {a : Outcome}

theorem reserve_le (p : Process) (target : Address) (value : Nat) :
    reserve p target value ≤ p.env.gas - fee p target value :=
  Nat.le_trans (Nat.min_le_right _ _) (Nat.sub_le ..)

theorem metered (ran : run (entry p target value) (child p target value args) = some a) :
    a.gasLeft ≤ grant p target value := Execution.metered ran

theorem exactGas (ran : run (entry p target value) (child p target value args) = some a)
    (paid : fee p target value ≤ p.env.gas) (rest : List Nat) :
    (finish p target value args rest a).env.gas =
      p.env.gas - (fee p target value - Send.grant value + (grant p target value - a.gasLeft)) := by
  have charged := metered ran
  have reserved := reserve_le p target value
  have covered : Send.grant value ≤ fee p target value := by
    unfold fee Send.fee Send.grant; split <;> split <;> omega
  change p.env.gas - fee p target value - reserve p target value + a.gasLeft = _
  unfold grant at *
  omega

theorem rollback (failed : a.exit.success = false) :
    (finish p target value args rest a).journal = p.journal.touch target := by
  simp only [finish,a.rollback _ failed]; rfl

theorem committed (ok : a.exit.success = true) :
    (finish p target value args rest a).journal = {a.pending with depth := p.journal.depth} := by
  simp [finish,Attempt.finish,ok]

theorem image_eq (ran : run (entry p target value) (child p target value args) = some a)
    (rest : List Nat) : image (finish p target value args rest a) = image p := by
  have code := (watchRun (protect := fun _ _ _ => True) (fun _ _ => True.intro) rfl ran).2.2
  cases ok : a.exit.success
  · rw [image,rollback ok]; rfl
  · rw [image,committed ok]
    change a.pending.ledger.code p.env.codeAt = _
    rw [code]
    simp only [entry,Send.entry,Ledger.transfer]
    split <;> rfl

theorem logs (ran : run (entry p target value) (child p target value args) = some a)
    (rest : List Nat) : ∃ tail,
    (finish p target value args rest a).journal.ledger.state.logs =
       p.journal.ledger.state.logs ++ tail ∧ (a.exit.success = false → tail = []) := by
  cases ok : a.exit.success
  · rw [rollback ok]
    exact ⟨[],(List.append_nil _).symm, fun _ => rfl⟩
  · have hist := logs_prefix ran
    simp only [entry,Send.entry,Ledger.transfer] at hist
    have prior : p.journal.ledger.state.logs <+: a.pending.ledger.state.logs := by
      split at hist <;> exact hist
    obtain ⟨tail,h⟩ := prior
    rw [committed ok]
    exact ⟨tail,h.symm,by simp⟩

theorem ticket_entry (p : Process) (target : Address) (value : Nat) (args : Bytes) (rest : List Nat) :
    (ticket p target value args rest).entry = entry p target value := rfl

theorem resumed (p : Process) (target : Address) (value : Nat) (args : Bytes) (rest : List Nat)
    (a : Outcome) :
    resume (ticket p target value args rest) a = finish p target value args rest a := rfl

theorem Site.fits (h : Site p target value args rest) : args.length ≤ p.cpu.memory.length := by
  have he := congrArg List.length h.payload
  rw [List.length_take] at he
  omega

theorem Site.size (h : Site p target value args rest) :
    (request p target value args rest).memorySize (atCall p).cpu.memory =
      32 * EVM.words p.cpu.memory.length := by
  have len (n : Nat) : endOf 0 n = n := by simp [endOf];omega
  have bounded : max args.length 32 ≤ p.cpu.memory.length := Nat.max_le.mpr ⟨h.fits,h.room⟩
  simp only [Message.memorySize,request,len,atCall,Balance.atCall,next,Nat.max_eq_left bounded]

theorem Site.input (h : Site p target value args rest) : EVM.slice (buffer p) 0 args.length = args := by
  simp [EVM.slice,buffer,StaticRead.buffer_eq,List.take_append_of_le_length h.fits,h.payload]

theorem Site.reach (h : Site p target value args rest) (gas : 2 ≤ p.env.gas) :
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

theorem Site.dispatch (h : Site p target value args rest) :
    beginCall (atCall p) =
      if invalid p target value then .exception
      else if denied p value then .refused (declined p target value rest)
      else .entered (ticket p target value args rest) := by
  have decoded : beginCall (atCall p) = invoke (atCall p) (request p target value args rest) := by
    change (match parse ((image p)[p.cpu.pc+1]?.getD 0) ((p.env.gas-2)::p.cpu.stack) with
       | .unsupported => _
       | .underflow => _
       | .call m => _) = _
    rw [h.call,h.stack]
    have addr : Fin.ofNat (2^160) target.val = target := Fin.ext (Nat.mod_eq_of_lt target.isLt)
    change invoke (atCall p) ⟨.call value,Fin.ofNat _ target.val,p.env.gas-2,0,args.length,0,32,rest⟩ = _
    rw [addr]
    rfl
  have priced : overhead (atCall p) (request p target value args rest) = Send.fee p target value := by
    have eq : EVM.memCost (32*EVM.words p.cpu.memory.length) =
        EVM.memCost (atCall p).cpu.memory.length := by
      change EVM.memCost _ = EVM.memCost p.cpu.memory.length
      have round (x : Nat) : EVM.words (32 * x) = x := by unfold EVM.words; omega
      simp only [EVM.memCost,round]
    simp only [overhead,h.size,eq,Nat.sub_self,Nat.zero_add]
    rfl
  have paid : (atCall p).env.gas - Send.fee p target value = p.env.gas - fee p target value := by
    change p.env.gas - 2 - Send.fee p target value = _
    rw [Nat.sub_sub]; rfl
  have low : (atCall p).env.gas < Send.fee p target value ↔ p.env.gas < fee p target value := by
    have positive : 0 < Send.fee p target value := by unfold Send.fee; split <;> omega
    change p.env.gas - 2 < Send.fee p target value ↔ p.env.gas < 2+Send.fee p target value
    omega
  have query : EVM.slice (EVM.slice (atCall p).cpu.memory 0 (32 * EVM.words p.cpu.memory.length))
      (request p target value args rest).inOffset (request p target value args rest).inSize = args := h.input
  rw [decoded,invoke,priced,h.size,paid]
  simp only [low,query]
  by_cases short : p.env.gas < fee p target value
  · rw [ite_eq_left short,ite_eq_left (show invalid p target value from .inl short)]
  rw [ite_eq_right short]
  have framing : (atCall p).env.child (request p target value args rest).kind
      (request p target value args rest).target args
      (forwarded (p.env.gas - fee p target value) (request p target value args rest).requested +
        stipend (request p target value args rest)) =
      if p.env.readOnly = true ∧ value ≠ 0 then none else some (child p target value args) := by
    simp [request,Frame.child,child,stipend,Message.transfer,grant,reserve,Send.grant,atCall,
      Balance.atCall,next]
    split <;> rfl
  rw [framing]
  by_cases ro : p.env.readOnly = true ∧ value ≠ 0
  · rw [ite_eq_left ro,ite_eq_left (show invalid p target value from .inr ro)]
  rw [ite_eq_right ro,ite_eq_right (show ¬ invalid p target value from not_or_intro short ro)]
  have no : finishCall (ticket p target value args rest)
      ⟨p.journal.touch target,.refused,grant p target value,[]⟩ = declined p target value rest := by
    simp only [finishCall,ticket,grant,List.append_nil,← Nat.add_assoc,Nat.sub_add_cancel (reserve_le ..)]
    rfl
  change (if denied p value then Begin.refused (finishCall (ticket p target value args rest)
      ⟨p.journal.touch target,.refused,grant p target value,[]⟩)
    else Begin.entered (ticket p target value args rest)) = _
  rw [no]

theorem Site.opcode (h : Site p target value args rest) :
    step (atCall p) =
      if invalid p target value then .halt .exception 0
      else if denied p value then .next (declined p target value rest)
      else .enter (ticket p target value args rest) := by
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
  by_cases bad : invalid p target value
  · rw [ite_eq_left bad,ite_eq_left bad]; rfl
  rw [ite_eq_right bad,ite_eq_right bad]
  by_cases deny : denied p value
  · rw [ite_eq_left deny,ite_eq_left deny]; rfl
  · rw [ite_eq_right deny,ite_eq_right deny]; rfl

theorem Site.exception (h : Site p target value args rest) (bad : invalid p target value) (j : State) :
    eval j p = some ⟨j,.exception,0,p.observations⟩ := by
  by_cases low : p.env.gas < 2
  · exact short (step_gas h.op) low j
  have stop : step (atCall p) = .halt .exception 0 := by rw [h.opcode,ite_eq_left bad]
  rw [eval_next (h.reach (Nat.le_of_not_lt low))]
  exact halt stop j

theorem Site.reached (h : Site p target value args rest) (ok : ¬invalid p target value) :
    step p = .next (atCall p) :=
  h.reach (Nat.le_trans (Nat.le_add_right 2 _) (Nat.le_of_not_lt (not_or.mp ok).1))

theorem Site.refusal (h : Site p target value args rest) (ok : ¬invalid p target value)
    (deny : denied p value) (j : State) :
    eval j p = eval j (declined p target value rest) := by
  rw [eval_next (h.reached ok)]
  apply eval_next
  rw [h.opcode,ite_eq_right ok,ite_eq_left deny]

theorem Site.entered (h : Site p target value args rest) (ok : ¬invalid p target value)
    (go : ¬denied p value) (j : State) :
    eval j p = (run (entry p target value) (child p target value args)).bind
      (fun a => eval j (finish p target value args rest a)) := by
  have routed : beginCall (atCall p) = .entered (ticket p target value args rest) := by
    rw [h.dispatch,ite_eq_right ok,ite_eq_right go]
  rw [eval_next (h.reached ok),eval_enter routed,ticket_entry]
  rfl

theorem Site.received (h : Site p target value args rest) (ok : ¬invalid p target value)
    (go : ¬denied p value) (ran : run (entry p target value) (child p target value args) = some a)
    (j : State) : eval j p = eval j (finish p target value args rest a) := by
  rw [h.entered ok go,ran]; rfl

theorem Site.returned (h : Site p target value args rest) (ok : ¬invalid p target value)
    (go : ¬denied p value) (ran : run (entry p target value) (child p target value args) = some a) :
    Path p (finish p target value args rest a) :=
  fun j _ tail => (h.received ok go ran j).trans tail

theorem Site.unsupported (h : Site p target value args rest) (ok : ¬invalid p target value)
    (go : ¬denied p value) (absent : run (entry p target value) (child p target value args) = none)
    (j : State) : eval j p = none := by
  rw [h.entered ok go,absent]; rfl

theorem Site.execute (h : Site p target value args rest) (j : State) :
    eval j p =
      if invalid p target value then some ⟨j,.exception,0,p.observations⟩
      else if denied p value then eval j (declined p target value rest)
      else (run (entry p target value) (child p target value args)).bind
        (fun a => eval j (finish p target value args rest a)) := by
  split
  · exact h.exception (by assumption) j
  next ok =>
    split
    · exact h.refusal ok (by assumption) j
    · exact h.entered ok (by assumption) j

end FormalEVM.World.Execution.PeerCall

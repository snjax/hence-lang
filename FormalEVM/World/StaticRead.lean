import FormalEVM.World.BalanceCall

/-! A GAS STATICCALL site with arbitrary input at an explicit offset and one output
    word at offset 0. The memory already contains both regions. It need not
    have been rounded up to the next word before the call. -/
namespace FormalEVM.World.Execution.StaticRead
open Calls
set_option maxRecDepth 8000
set_option maxHeartbeats 620000

-- These parts of the instruction do not depend on the query.
abbrev fee := Balance.fee
abbrev grant := Balance.grant
abbrev entry := Balance.entry
abbrev atCall := Balance.atCall

def buffer (p : Process) : Bytes :=
  EVM.slice p.cpu.memory 0 (32 * EVM.words p.cpu.memory.length)

def child (p : Process) (target : Address) (args : Bytes) : Frame :=
  ⟨target,target,p.env.owner,0,args,grant p target,true⟩

def request (p : Process) (target : Address) (args : Bytes) (rest : List Nat)
    (off : Nat := 0) : Message :=
  ⟨.staticCall,target,p.env.gas-2,off,args.length,0,32,rest⟩

def ticket (p : Process) (target : Address) (args : Bytes) (rest : List Nat)
    (off : Nat := 0) : Call :=
  let paused : Process :=
    {env := {p.env with gas := p.env.gas - fee p target - grant p target}
     cpu := ⟨p.cpu.pc+2,rest,buffer p⟩
     journal := p.journal.touch target
     observations := p.observations}
  ⟨paused,request p target args rest off,child p target args⟩

def memory (p : Process) (ex : Exit) : Bytes :=
  EVM.put (buffer p) 0 ((data ex).take 32)

def finish (p : Process) (target : Address) (args : Bytes) (rest : List Nat) (a : Outcome) :
    Process :=
  {env := {p.env with gas := p.env.gas - fee p target - grant p target + a.gasLeft}
   cpu := ⟨p.cpu.pc+2,(if a.exit.success then 1 else 0)::rest,memory p a.exit⟩
   journal := {a.finish (p.journal.touch target) with depth := p.journal.depth}
   returnData := data a.exit
   observations := p.observations ++ (⟨.staticCall,child p target args,a.exit,a.gasLeft⟩ :: a.observed)}

def declined (p : Process) (target : Address) (rest : List Nat) : Process :=
  {env := {p.env with gas := p.env.gas - fee p target}
   cpu := ⟨p.cpu.pc+2,0::rest,buffer p⟩
   journal := p.journal.touch target
   observations := p.observations}

structure Site (p : Process) (target : Address) (args : Bytes) (rest : List Nat)
    (off : Nat := 0) : Prop where
  op : opcode p = 0x5a
  call : (image p)[p.cpu.pc+1]? = some 0xfa
  stack : p.cpu.stack = target.val::off::args.length::0::32::rest
  payload : (p.cpu.memory.drop off).take args.length = args
  room : 32 ≤ p.cpu.memory.length
  width : rest.length ≤ 1018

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

theorem ledger (ran : run (entry p target) (child p target args) = some a) (rest : List Nat) :
    (finish p target args rest a).journal.ledger = p.journal.ledger := by
  simp only [finish,Attempt.finish]
  split
  · exact (readOnly ran rfl).1
  · rfl

theorem image_eq (ran : run (entry p target) (child p target args) = some a) (rest : List Nat) :
    image (finish p target args rest a) = image p := by rw [image,ledger ran]; rfl

theorem observed (ran : run (entry p target) (child p target args) = some a) (rest : List Nat) :
    (finish p target args rest a).observations =
      p.observations ++ (⟨.staticCall,child p target args,a.exit,a.gasLeft⟩ :: a.observed) ∧
    ∀ o ∈ a.observed, o.frame.readOnly = true := ⟨rfl,(readOnly ran rfl).2⟩

theorem padded (p : Process) : p.cpu.memory.length ≤ 32 * EVM.words p.cpu.memory.length := by
  unfold EVM.words; omega

theorem buffer_eq (p : Process) : buffer p =
    p.cpu.memory ++ List.replicate (32 * EVM.words p.cpu.memory.length - p.cpu.memory.length) 0 := by
  rw [buffer,EVM.slice,List.drop_zero,List.take_of_length_le (padded p)]

theorem buffer_length (p : Process) : (buffer p).length = 32 * EVM.words p.cpu.memory.length := by
  rw [buffer_eq,List.length_append,List.length_replicate,Nat.add_sub_of_le (padded p)]

theorem memory_length (room : 32 ≤ p.cpu.memory.length) (ex : Exit) :
    (memory p ex).length = 32 * EVM.words p.cpu.memory.length := by
  have bound := padded p
  unfold memory EVM.put
  split <;> simp [EVM.slice,buffer_length] <;> omega

theorem copied (p : Process) (ex : Exit) (full : 32 ≤ (data ex).length) :
    EVM.read 32 (memory p ex) = EVM.read 32 (data ex) := by
  have len : ((data ex).take 32).length = 32 := by rw [List.length_take,Nat.min_eq_left full]
  have nonempty : ((data ex).take 32).isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr (fun bad => by rw [bad] at len; contradiction)
  have front (xs ys : Bytes) : EVM.read xs.length (xs ++ ys) = EVM.read xs.length xs := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => simp [EVM.read,ih]
  have echo (tail : Bytes) :
      EVM.read 32 ((data ex).take 32 ++ tail) = EVM.read 32 ((data ex).take 32) := by
    simpa only [len] using front ((data ex).take 32) tail
  have original := echo ((data ex).drop 32)
  rw [List.take_append_drop] at original
  simp only [memory,EVM.put,nonempty,Bool.false_eq_true,↓reduceIte,EVM.slice,List.take_zero,
    List.length_nil,Nat.sub_zero,List.replicate_zero,List.nil_append]
  exact (echo _).trans original.symm

variable {off : Nat}

theorem Site.window (h : Site p target args rest off) :
    args.length ≤ p.cpu.memory.length - off := by
  have he := congrArg List.length h.payload
  rw [List.length_take,List.length_drop] at he
  omega

theorem Site.fits (h : Site p target args rest off) : args.length ≤ p.cpu.memory.length := by
  have := h.window
  omega

theorem Site.size (h : Site p target args rest off) :
    (request p target args rest off).memorySize (atCall p).cpu.memory =
      32 * EVM.words p.cpu.memory.length := by
  have bounded : max (endOf off args.length) 32 ≤ p.cpu.memory.length := by
    have := h.window
    exact Nat.max_le.mpr ⟨by unfold endOf; split <;> omega,h.room⟩
  simp only [Message.memorySize,request,show endOf 0 32 = 32 from rfl,
    atCall,Balance.atCall,next,Nat.max_eq_left bounded]

theorem Site.input (h : Site p target args rest off) :
    EVM.slice (buffer p) off args.length = args := by
  have fits : args.length ≤ (p.cpu.memory.drop off).length := by simpa using h.window
  simp [EVM.slice,buffer_eq,List.drop_append,List.take_append_of_le_length fits,h.payload]

theorem Site.reach (h : Site p target args rest off) (gas : 2 ≤ p.env.gas) :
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

theorem Site.dispatch (h : Site p target args rest off) :
    beginCall (atCall p) =
      if p.env.gas < fee p target then .exception
      else if p.journal.depth + 1 > 1024 then .refused (declined p target rest)
      else .entered (ticket p target args rest off) := by
  have decoded : beginCall (atCall p) = invoke (atCall p) (request p target args rest off) := by
    change (match parse ((image p)[p.cpu.pc+1]?.getD 0) ((p.env.gas-2)::p.cpu.stack) with
       | .unsupported => _
       | .underflow => _
       | .call m => _) = _
    rw [h.call,h.stack]
    have addr : Fin.ofNat (2^160) target.val = target := Fin.ext (Nat.mod_eq_of_lt target.isLt)
    change invoke (atCall p) ⟨.staticCall,Fin.ofNat _ target.val,p.env.gas-2,off,args.length,0,32,rest⟩ = _
    rw [addr]
    rfl
  let access := if p.journal.warm target then 100 else 2600
  have priced : overhead (atCall p) (request p target args rest off) = access := by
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
      (request p target args rest off).inOffset (request p target args rest off).inSize = args := h.input
  rw [decoded,invoke,priced,h.size,paid]
  simp only [low,query]
  split
  · rfl
  have refused : finishCall (ticket p target args rest off) (Balance.stop p target) =
      declined p target rest := by
    simp only [finishCall,ticket,Balance.stop,List.append_nil]
    have safe : grant p target ≤ p.env.gas - fee p target := Balance.grant_le p target
    rw [Nat.sub_add_cancel safe]; rfl
  change (if p.journal.depth + 1 > 1024 ∨ p.journal.ledger.balance p.env.owner < 0 then
    Begin.refused (finishCall (ticket p target args rest off) (Balance.stop p target))
    else Begin.entered (ticket p target args rest off)) = _
  simp only [Nat.not_lt_zero,or_false,refused]

theorem ticket_entry (p : Process) (target : Address) (args : Bytes) (rest : List Nat) :
    (ticket p target args rest off).entry = entry p target := by
  simp [Ticket.entry,ticket,request,entry,Balance.entry,Ledger.transfer,Message.transfer,Journal.touch]

theorem resumed (p : Process) (target : Address) (args : Bytes) (rest : List Nat) (a : Outcome) :
    resume (ticket p target args rest off) a = finish p target args rest a := rfl

theorem Site.opcode (h : Site p target args rest off) :
    step (atCall p) = if p.env.gas < fee p target then .halt .exception 0
      else if p.journal.depth + 1 > 1024 then .next (declined p target rest)
      else .enter (ticket p target args rest off) := by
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

theorem Site.deep (h : Site p target args rest off) (paid : fee p target ≤ p.env.gas)
    (depth : p.journal.depth+1 > 1024) : Path p (declined p target rest) :=
  fun j _ tail => (h.refusal paid depth j).trans tail

theorem Site.entered (h : Site p target args rest off) (paid : fee p target ≤ p.env.gas)
    (depth : p.journal.depth+1 ≤ 1024) (j : State) :
    eval j p = (run (entry p target) (child p target args)).bind
      (fun a => eval j (finish p target args rest a)) := by
  have go : beginCall (atCall p) = .entered (ticket p target args rest off) := by
    rw [h.dispatch,ite_eq_right (Nat.not_lt_of_ge paid),ite_eq_right (Nat.not_lt_of_ge depth)]
  rw [eval_next (h.reach (Nat.le_trans (Nat.le_of_lt (Balance.fee_pos p target)) paid)),eval_enter go,ticket_entry]
  rfl

theorem Site.received (h : Site p target args rest off) (paid : fee p target ≤ p.env.gas)
    (depth : p.journal.depth+1 ≤ 1024)
    (ran : run (entry p target) (child p target args) = some a) (j : State) :
    eval j p = eval j (finish p target args rest a) := by
  rw [h.entered paid depth,ran]
  rfl

theorem Site.returned (h : Site p target args rest off) (paid : fee p target ≤ p.env.gas)
    (depth : p.journal.depth+1 ≤ 1024)
    (ran : run (entry p target) (child p target args) = some a) : Path p (finish p target args rest a) :=
  fun j _ tail => (h.received paid depth ran j).trans tail

theorem Site.unsupported (h : Site p target args rest off) (paid : fee p target ≤ p.env.gas)
    (depth : p.journal.depth+1 ≤ 1024)
    (absent : run (entry p target) (child p target args) = none) (j : State) :
    eval j p = none := by
  rw [h.entered paid depth,absent]
  rfl

theorem Site.run_none {j : State} {f : Frame} (h : Site p target args rest off)
    (reached : eval j (start j f) = eval j p) (paid : fee p target ≤ p.env.gas)
    (depth : p.journal.depth+1 ≤ 1024)
    (absent : run (entry p target) (child p target args) = none) :
    run j f = none := by
  rw [run]
  split
  · rfl
  · exact reached.trans (h.unsupported paid depth absent j)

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

end FormalEVM.World.Execution.StaticRead

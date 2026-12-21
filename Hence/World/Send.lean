import Hence.World.Stipend
import Hence.World.ExactPath
import Hence.Proof.Steps

/-! Empty-calldata CALL with requested gas zero. A nonzero value grants
    the recipient 2300 gas. For zero value this exact stack grants zero.
    The recipient can be any address. Unsupported runs propagate as none. -/
namespace Hence.World.Execution.Send
open Calls
set_option maxRecDepth 9000
set_option maxHeartbeats 650000

def fee (p : Process) (to : Address) (n : Nat) : Nat :=
  (if p.journal.warm to then 100 else 2600) +
  if n = 0 then 0 else 9000 + if p.journal.ledger.alive to then 0 else 25000

def grant (n : Nat) := if n = 0 then 0 else 2300

def child (p : Process) (to : Address) (n : Nat) : Frame :=
  ⟨to,to,p.env.owner,n,[],grant n,p.env.readOnly⟩

def entry (p : Process) (to : Address) (n : Nat) : State :=
  {p.journal.touch to with
    ledger := p.journal.ledger.transfer p.env.owner to n
    depth := p.journal.depth+1}

def request (to : Address) (n : Nat) (rest : List Nat) : Message :=
  ⟨.call n,to,0,0,0,0,0,rest⟩

def ticket (p : Process) (to : Address) (n : Nat) (rest : List Nat) : Call :=
  let paused : Process :=
    {env := {p.env with gas := p.env.gas - fee p to n}
     cpu := ⟨p.cpu.pc+1,rest,p.cpu.memory⟩
     journal := p.journal.touch to
     observations := p.observations}
  ⟨paused,request to n rest,child p to n⟩

def finish (p : Process) (to : Address) (n : Nat) (rest : List Nat) (a : Outcome) : Process :=
  {env := {p.env with gas := p.env.gas - fee p to n + a.gasLeft}
   cpu := ⟨p.cpu.pc+1,(if a.exit.success then 1 else 0)::rest,p.cpu.memory⟩
   journal := {a.finish (p.journal.touch to) with depth := p.journal.depth}
   returnData := data a.exit
   observations := p.observations ++ (⟨.call n,child p to n,a.exit,a.gasLeft⟩ :: a.observed)}

/-- A depth or balance refusal touches the account and refunds the stipend.
    No actual child execution is observed in that case. -/
def declined (p : Process) (to : Address) (n : Nat) (rest : List Nat) : Process :=
  {env := {p.env with gas := p.env.gas - fee p to n + grant n}
   cpu := ⟨p.cpu.pc+1,0::rest,p.cpu.memory⟩
   journal := p.journal.touch to
   observations := p.observations}

abbrev invalid (p : Process) (to : Address) (n : Nat) :=
  p.env.gas < fee p to n ∨ (p.env.readOnly = true ∧ n ≠ 0)

abbrev denied (p : Process) (n : Nat) :=
  p.journal.depth + 1 > 1024 ∨ p.journal.ledger.balance p.env.owner < n

structure Site (p : Process) (to : Address) (n : Nat) (rest : List Nat) : Prop where
  op : opcode p = 0xf1
  stack : p.cpu.stack = 0::to.val::n::0::0::0::0::rest
  aligned : p.cpu.memory.length % 32 = 0
  width : rest.length ≤ 1017

variable {p : Process} {to : Address} {n : Nat} {rest : List Nat} {a : Outcome}

theorem grant_le (n : Nat) : grant n ≤ 2300 := by unfold grant; split <;> decide

theorem metered (ran : run (entry p to n) (child p to n) = some a) :
    a.gasLeft ≤ grant n := Execution.metered ran

theorem rollback (failed : a.exit.success = false) :
    (finish p to n rest a).journal = p.journal.touch to := by
  simp only [finish,a.rollback _ failed]; rfl

theorem commit (ok : a.exit.success = true) :
    (finish p to n rest a).journal = {a.pending with depth := p.journal.depth} := by
  simp only [finish,Attempt.finish,ok,↓reduceIte]

theorem effects (ran : run (entry p to n) (child p to n) = some a) (rest : List Nat) :
    Stipend.Preserved (if a.exit.success then entry p to n else p.journal)
      (finish p to n rest a).journal := by
  cases ok : a.exit.success
  · rw [rollback ok]
    exact .same rfl
  · rw [commit ok]
    exact (Stipend.effects (grant_le n) ran).trans (.same rfl)

theorem image_eq (ran : run (entry p to n) (child p to n) = some a) (rest : List Nat) :
    image (finish p to n rest a) = image p := by
  rw [image,(effects ran rest).code]
  simp only [entry,Ledger.transfer]
  split
  · split <;> rfl
  · rfl

theorem storage (ran : run (entry p to n) (child p to n) = some a) (rest : List Nat) :
    (finish p to n rest a).journal.ledger.state.current = p.journal.ledger.state.current := by
  rw [(effects ran rest).current]
  simp only [entry,Ledger.transfer]
  split
  · split <;> rfl
  · rfl

theorem balances (ran : run (entry p to n) (child p to n) = some a) (rest : List Nat) :
    (finish p to n rest a).journal.ledger.balance =
      if a.exit.success then (p.journal.ledger.transfer p.env.owner to n).balance
      else p.journal.ledger.balance := by
  rw [(effects ran rest).balance]; split <;> rfl

theorem conserved (ran : run (entry p to n) (child p to n) = some a)
    (funds : n ≤ p.journal.ledger.balance p.env.owner) (rest : List Nat) :
    let b := (finish p to n rest a).journal.ledger.balance
    let prior := p.journal.ledger.balance
    b p.env.owner + b to = prior p.env.owner + prior to ∧
    ∀ x, x ≠ p.env.owner → x ≠ to → b x = prior x := by
  dsimp only
  rw [balances ran]
  split
  · exact transferable _ _ _ funds
  · exact ⟨rfl,fun _ _ _ => rfl⟩

theorem logs (ran : run (entry p to n) (child p to n) = some a) (rest : List Nat) :
    ∃ tail, (finish p to n rest a).journal.ledger.state.logs =
      p.journal.ledger.state.logs ++ tail ∧ (a.exit.success = false → tail = []) := by
  cases ok : a.exit.success
  · rw [rollback ok]; exact ⟨[],(List.append_nil _).symm,fun _ => rfl⟩
  · obtain ⟨tail,h⟩ := (effects ran rest).logs
    simp only [ok,↓reduceIte,entry,Ledger.transfer] at h
    refine ⟨tail,?_,by simp⟩
    split at h <;> exact h

theorem ticket_entry (p : Process) (to : Address) (n : Nat) (rest : List Nat) :
    (ticket p to n rest).entry = entry p to n := rfl

theorem resumed (p : Process) (to : Address) (n : Nat) (rest : List Nat) (a : Outcome) :
    resume (ticket p to n rest) a = finish p to n rest a := rfl

private theorem size (h : Site p to n rest) :
    (request to n rest).memorySize p.cpu.memory = p.cpu.memory.length := by
  change 32 * EVM.words (max p.cpu.memory.length 0) = _
  rw [Nat.max_zero,EVM.words]
  have := h.aligned
  omega

private theorem priced (h : Site p to n rest) :
    overhead p (request to n rest) = fee p to n := by
  unfold overhead
  simp only [size h,Nat.sub_self,Nat.zero_add]
  rfl

theorem Site.dispatch (h : Site p to n rest) :
    beginCall p =
      if invalid p to n then .exception
      else if denied p n then .refused (declined p to n rest)
      else .entered (ticket p to n rest) := by
  have decoded : beginCall p = invoke p (request to n rest) := by
    have tag := h.op
    unfold opcode image at tag
    have addr : Fin.ofNat (2^160) to.val = to := Fin.ext (Nat.mod_eq_of_lt to.isLt)
    simp only [beginCall,parse,h.stack,tag,addr]
    rfl
  have mem : EVM.slice p.cpu.memory 0 p.cpu.memory.length = p.cpu.memory := by simp [EVM.slice]
  have arg : EVM.slice p.cpu.memory (request to n rest).inOffset (request to n rest).inSize = [] := by
    simp [request,EVM.slice]
  have given : forwarded (p.env.gas - fee p to n) (request to n rest).requested = 0 := by
    simp [request,forwarded]
  rw [decoded,invoke,priced h]
  by_cases low : p.env.gas < fee p to n
  · rw [ite_eq_left low,ite_eq_left (show invalid p to n from .inl low)]
  simp only [ite_eq_right low,size h,mem,arg,given,Nat.zero_add]
  have framing : p.env.child (request to n rest).kind (request to n rest).target []
      (stipend (request to n rest)) =
      if p.env.readOnly = true ∧ n ≠ 0 then none else some (child p to n) := by
    simp [request,Frame.child,child,stipend,Message.transfer,grant]
    split <;> rfl
  rw [framing]
  by_cases ro : p.env.readOnly = true ∧ n ≠ 0
  · rw [ite_eq_left ro,ite_eq_left (show invalid p to n from .inr ro)]
  rw [ite_eq_right ro,ite_eq_right (show ¬ invalid p to n from not_or_intro low ro)]
  have no : finishCall (ticket p to n rest)
      ⟨p.journal.touch to,.refused,grant n,[]⟩ = declined p to n rest := by
    simp only [finishCall,ticket,List.append_nil]; rfl
  change (if denied p n then Begin.refused (finishCall (ticket p to n rest)
      ⟨p.journal.touch to,.refused,grant n,[]⟩) else Begin.entered (ticket p to n rest)) = _
  rw [no]

theorem Site.opcode (h : Site p to n rest) :
    step p =
      if invalid p to n then .halt .exception 0
      else if denied p n then .next (declined p to n rest)
      else .enter (ticket p to n rest) := by
  have tag := h.op
  unfold Execution.opcode at tag
  rw [step,EVM.Storage.step,EVM.step]
  dsimp only
  rw [tag]
  change extra p = _
  rw [extra]
  dsimp only
  rw [tag,h.dispatch]
  by_cases bad : invalid p to n
  · rw [ite_eq_left bad,ite_eq_left bad]; rfl
  rw [ite_eq_right bad,ite_eq_right bad]
  by_cases deny : denied p n
  · rw [ite_eq_left deny,ite_eq_left deny]; rfl
  · rw [ite_eq_right deny,ite_eq_right deny]; rfl

theorem Site.exception (h : Site p to n rest) (bad : invalid p to n) (j : State) :
    eval j p = some ⟨j,.exception,0,p.observations⟩ := by
  have stop : step p = .halt .exception 0 := by rw [h.opcode,ite_eq_left bad]
  exact halt stop j

theorem Site.refusal (h : Site p to n rest) (ok : ¬invalid p to n) (deny : denied p n) (j : State) :
    eval j p = eval j (declined p to n rest) := by
  apply eval_next
  rw [h.opcode,ite_eq_right ok,ite_eq_left deny]

theorem Site.entered (h : Site p to n rest) (ok : ¬invalid p to n) (go : ¬denied p n) (j : State) :
    eval j p = (run (entry p to n) (child p to n)).bind
      (fun a => eval j (finish p to n rest a)) := by
  have routed : beginCall p = .entered (ticket p to n rest) := by
    rw [h.dispatch,ite_eq_right ok,ite_eq_right go]
  rw [eval_enter routed,ticket_entry]
  rfl

theorem Site.received (h : Site p to n rest) (ok : ¬invalid p to n) (go : ¬denied p n)
    (ran : run (entry p to n) (child p to n) = some a) (j : State) :
    eval j p = eval j (finish p to n rest a) := by
  rw [h.entered ok go,ran]; rfl

theorem Site.returned (h : Site p to n rest) (ok : ¬invalid p to n) (go : ¬denied p n)
    (ran : run (entry p to n) (child p to n) = some a) : Path p (finish p to n rest a) :=
  fun j _ tail => (h.received ok go ran j).trans tail

theorem Site.unsupported (h : Site p to n rest) (ok : ¬invalid p to n) (go : ¬denied p n)
    (absent : run (entry p to n) (child p to n) = none) (j : State) :
    eval j p = none := by
  rw [h.entered ok go,absent]; rfl

theorem Site.execute (h : Site p to n rest) (j : State) :
    eval j p =
      if invalid p to n then some ⟨j,.exception,0,p.observations⟩
      else if denied p n then eval j (declined p to n rest)
      else (run (entry p to n) (child p to n)).bind (fun a => eval j (finish p to n rest a)) := by
  split
  · exact h.exception (by assumption) j
  next ok =>
    split
    · exact h.refusal ok (by assumption) j
    · exact h.entered ok (by assumption) j

/-- The byte at pc is CALL. After it the parent checks the status bit with
    ISZERO, PUSH1 reject, JUMPI. Rejection uses a shared empty REVERT. -/
structure Guard (c : Bytes) (pc reject : Nat) : Prop where
  zero : (c[pc+1]?.getD 0).toNat = 0x15
  push : (c[pc+2]?.getD 0).toNat = 0x60
  dst : EVM.read 1 (c.drop (pc+3)) = reject
  jump : (c[pc+4]?.getD 0).toNat = 0x57
  valid : reject ∈ EVM.jumpdests c
  dest : (c[reject]?.getD 0).toNat = 0x5b
  offset : (c[reject+1]?.getD 0).toNat = 0x5f
  size : (c[reject+2]?.getD 0).toNat = 0x5f
  revert : (c[reject+3]?.getD 0).toNat = 0xfd

/-- q is the state immediately after CALL. The success continuation keeps
    its return data and its full observation history, even for nested calls. -/
def proceed (q : Process) (rest : List Nat) : Process :=
  next q 16 ⟨q.cpu.pc+4,rest,q.cpu.memory⟩ q.journal

def settle (j : State) (q : Process) (rest : List Nat) (ok : Bool) : Option Outcome :=
  if q.env.gas < (if ok then 16 else 21) then some ⟨j,.exception,0,q.observations⟩
  else if ok then eval j (proceed q rest)
  else some ⟨j,.reverted [],q.env.gas - 21,q.observations⟩

variable {c : Bytes} {pc reject : Nat}

private theorem Guard.route (h : Guard c pc reject) (i : EVM.Input) (m : Bytes) (ok : Bool)
    (width : rest.length ≤ 1022) :
    EVM.Path c i ⟨pc+1,(if ok then 1 else 0)::rest,m⟩ 16
      ⟨if ok then pc+5 else reject,rest,m⟩ := by
  let bad := EVM.flag ((if ok then 1 else 0) = 0)
  have op : EVM.step c i ⟨pc+1,(if ok then 1 else 0)::rest,m⟩ =
      .next 3 ⟨pc+2,bad::rest,m⟩ := by simp only [EVM.step,h.zero]; rfl
  have eq : (if bad = 0 then (pc+4)+1 else reject) = (if ok then pc+5 else reject) := by
    cases ok <;> rfl
  rw [←eq]
  refine EVM.Path.first op (by simp; omega) ?_
  refine EVM.Path.first (Proof.Steps.push1 h.push h.dst) (by simp; omega) ?_
  exact EVM.Path.first (Proof.Steps.conditional h.jump h.valid) (by simp; omega) (.refl _)

private theorem Guard.rejectPath (h : Guard c pc reject) (i : EVM.Input) (m : Bytes)
    (width : rest.length ≤ 1022) :
    EVM.Path c i ⟨reject,rest,m⟩ 5 ⟨reject+3,0::0::rest,m⟩ := by
  refine EVM.Path.first (g:=1) (b:=⟨reject+1,rest,m⟩) (by simp only [EVM.step,h.dest])
    (by simp; omega) ?_
  refine EVM.Path.first (g:=2) (b:=⟨reject+2,0::rest,m⟩)
    (by simp only [EVM.step,h.offset]) (by simp; omega) ?_
  exact EVM.Path.first (g:=2) (by simp only [EVM.step,h.size]) (by simp; omega) (.refl _)

theorem Guard.check {q : Process} (h : Guard (image q) pc reject) (j : State) (ok : Bool)
    (atPC : q.cpu.pc = pc+1) (stack : q.cpu.stack = (if ok then 1 else 0)::rest)
    (width : rest.length ≤ 1022) : eval j q = settle j q rest ok := by
  have cpu : q.cpu = ⟨pc+1,(if ok then 1 else 0)::rest,q.cpu.memory⟩ := by
    rw [← atPC,← stack]
  have routePath := h.route (Pure.input q.env) q.cpu.memory ok width
  rw [←cpu] at routePath
  cases ok with
  | true =>
    change EVM.Path _ _ _ 16 ⟨pc+5,rest,q.cpu.memory⟩ at routePath
    change eval j q = if q.env.gas < 16 then some ⟨j,.exception,0,q.observations⟩
      else eval j (proceed q rest)
    split
    · exact pure_short routePath (by assumption) j
    next ok =>
      rw [eval_pure routePath (Nat.le_of_not_lt ok),proceed,atPC]
  | false =>
    change EVM.Path _ _ _ 16 ⟨reject,rest,q.cpu.memory⟩ at routePath
    have path := routePath.trans (h.rejectPath _ _ width)
    change eval j q = if q.env.gas < 21 then some ⟨j,.exception,0,q.observations⟩
      else some ⟨j,.reverted [],q.env.gas - 21,q.observations⟩
    split
    · exact pure_short path (by assumption) j
    next ok =>
      rw [eval_pure path (Nat.le_of_not_lt ok)]
      let last := next q 21 ⟨reject+3,0::0::rest,q.cpu.memory⟩ q.journal
      have stop : EVM.step (image last) (Pure.input last.env) last.cpu = .halt 0 true [] := by
        change EVM.step (image q) _ ⟨reject+3,0::0::rest,q.cpu.memory⟩ = _
        simp only [EVM.step,h.revert]; rfl
      exact halt (halt_pure stop (Nat.zero_le _)) j

/-- Full result check for any parent budget, any amount, any recipient.
    A failed or declined call always rolls the caller back to j, including
    earlier storage writes and logs. Interpreter absence stays explicit. -/
theorem Site.checked (h : Site p to n rest) (g : Guard (image p) p.cpu.pc reject) (j : State) :
    eval j p =
      if invalid p to n then some ⟨j,.exception,0,p.observations⟩
      else if denied p n then settle j (declined p to n rest) rest false
      else (run (entry p to n) (child p to n)).bind
        (fun a => settle j (finish p to n rest a) rest a.exit.success) := by
  rw [h.execute]
  split
  · rfl
  split
  · exact Guard.check (q:=declined p to n rest) g j false rfl rfl (Nat.le_trans h.width (by decide))
  cases ran : run (entry p to n) (child p to n) with
  | none => rfl
  | some a =>
    have same : Guard (image (finish p to n rest a)) p.cpu.pc reject := by
      rw [image_eq ran]; exact g
    exact Guard.check same j a.exit.success rfl rfl (Nat.le_trans h.width (by decide))

end Hence.World.Execution.Send

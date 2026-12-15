import FormalEVM.IR.Auto.ServicePerform
import FormalEVM.Market.Token.Memory

/-! Bind the token payout and the optional ETH refund to the checked price
    limits. Every label, byte and storage path is supplied by the lifter.
    No callback results, balances or token behavior are assumed. -/
namespace FormalEVM.IR.Auto.ServicePayout
open EVM World.Execution
open World hiding Bytes
set_option maxHeartbeats 900000

structure Certificate (code : Bytes) (queryAt reject exit : Nat)
    (locks : ServiceReserve.Sites) (sites : ServicePriceInputs.Sites)
    (out : ServicePriceLimits.Targets) (perform gas tokenPaid : Nat) : Prop where
  limits : ServicePriceLimits.Certificate code queryAt reject exit locks sites out
  shared : Shared code reject perform gas
  valid : tokenPaid ∈ jumpdests code
  refund : Send.Guard code out.refund reject
  resume : ∀ (i : Input) (e : Storage.Env) (s : Storage.State) (x t : Nat) (m : Bytes),
    Storage.Plain code i e ⟨out.refund+5,[x,t],m⟩ s 10
      ⟨out.payToken,[read 32 (i.data.drop 4),x,x,t],m⟩ s
  path : ∀ (i : Input) (e : Storage.Env) (s : Storage.State) (x y z : Nat) (to : Address)
    (m : Bytes), m.length = 64 →
    Storage.Plain code i e ⟨out.payToken,[x,y,z,to.val],m⟩ s 70
      ⟨perform,[68,0,32,tokenPaid,x,y,z,to.val],(Transfer.Request.transfer to x).bytes⟩ s

variable {code : Bytes} {queryAt reject exit perform gas tokenPaid : Nat}
  {locks sites} {out : ServicePriceLimits.Targets}
  {p : Process} {token to : Address} {x y z : Nat} {m : Bytes}
  (h : Certificate code queryAt reject exit locks sites out perform gas tokenPaid)

def packed (p : Process) (perform ret x y z : Nat) (to : Address) :=
  next p 70 ⟨perform,[68,0,32,ret,x,y,z,to.val],(Transfer.Request.transfer to x).bytes⟩ p.journal

include h

theorem Certificate.prepare (img : image p = code)
    (cpu : p.cpu = ⟨out.payToken,[x,y,z,to.val],m⟩) (len : m.length = 64) :
    Gate.Linear p 70 (packed p perform tokenPaid x y z to) := by
  have path := h.path (Pure.input p.env) (context p.journal p.env)
    (project p.journal p.env.owner) x y z to m len
  rw [←img,←cpu] at path
  simpa only [packed,applyStorage,next,patch_project] using Gate.Linear.storage (p:=p) path

theorem Certificate.checked (img : image p = code)
    (cpu : p.cpu = ⟨out.payToken,[x,y,z,to.val],m⟩) (len : m.length = 64)
    (fit : x < 2^256) (slot : (project p.journal p.env.owner).current 0 = token.val)
    (j : State) :
    eval j p = if p.env.gas < 70 then some ⟨j,.exception,0,p.observations⟩
      else invoke j (packed p perform tokenPaid x y z to) gas token (.transfer to x)
        tokenPaid [x,y,z,to.val] := by
  have path := h.prepare img cpu len
  split
  · exact path.low (by assumption) j
  next enough =>
    rw [path.paid (Nat.le_of_not_lt enough) j]
    exact h.shared.checked (p := packed p perform tokenPaid x y z to) (tail := [x,y,z,to.val]) (r := .transfer to x) img rfl fit slot (by simp) h.valid j

/-- At the actual GAS site, the generated CALL transfers to the recipient
    saved by the price route. The interval covers reentrant observations. -/
theorem Certificate.bound (img : image p = code) (owner : p.env.codeAt = p.env.owner)
    (busy : Gate.locked p.journal p.env.owner)
    (cpu : p.cpu = ⟨out.payToken,[x,y,z,to.val],m⟩) (len : m.length = 64)
    (fit : x < 2^256) (slot : (project p.journal p.env.owner).current 0 = token.val) :
    let start := packed p perform tokenPaid x y z to
    let r := Transfer.Request.transfer to x
    let xs := [tokenPaid,x,y,z,to.val]
    let q := ready start gas token r xs
    Gate.Linear p 70 start ∧ Gate.Linear start (cost start) q ∧
    Transfer.Site q token r xs ∧ Market.Request.Binds q (Market.Request.write token r)
      (Transfer.child q token r) ∧ Gate.locked (Transfer.entry q token) p.env.owner ∧
    ∀ a, run (Transfer.entry q token) (Transfer.child q token r) = some a →
      Gate.Covered p.env.owner (Transfer.entry q token) (Transfer.child q token r) a ∧
      Gate.Interval q (Transfer.finish q token r xs a) := by
  intro start r xs q
  obtain ⟨path,site⟩ := h.shared.prepared (p:=start) (r:=r) (xs:=xs) img rfl fit slot (by simp [xs])
  refine ⟨h.prepare img cpu len,path,site,Market.Request.transfer q token fit,busy,?_⟩
  intro a ran
  exact h.shared.transferLocked (p:=q) img owner busy ran xs

/-- The refund is paid to the original caller, even when a distinct address
    receives the tokens. CALL failure and absence of a child receipt are
    handled by the guard, independently of the refund value. -/
theorem Certificate.refundChecked (img : image p = code)
    (cpu : p.cpu = ⟨out.refund,[0,p.env.sender.val,p.env.value-x,0,0,0,0,x,to.val],m⟩)
    (len : m.length = 64) (excess : x < p.env.value) (j : State) :
    let n := p.env.value - x
    let rest := [x,to.val]
    let caller := p.env.sender
    let child := Send.child p caller n
    Send.Site p caller n rest ∧
    Market.Request.Binds p (Exchange.Payment.request caller n) child ∧ child.gas = 2300 ∧
    eval j p =
      if Send.invalid p caller n then some ⟨j,.exception,0,p.observations⟩
      else if Send.denied p n then Send.settle j (Send.declined p caller n rest) rest false
      else (run (Send.entry p caller n) child).bind
        (fun a => Send.settle j (Send.finish p caller n rest a) rest a.exit.success) := by
  intro n rest caller child
  have site : Send.Site p caller n rest :=
    ⟨by rw [opcode,img,cpu]; exact h.limits.call,by rw [cpu],
      by rw [cpu]; exact len ▸ (by decide : 64 % 32 = 0), by simp [rest]⟩
  obtain ⟨binds,grant⟩ := Market.Request.payment p caller n
  refine ⟨site,binds,grant.trans ?_,site.checked (reject:=reject) ?_ j⟩
  · exact ite_eq_right (Nat.sub_ne_zero_of_lt excess)
  · rw [img,cpu]; exact h.refund

theorem Certificate.refundLocked (img : image p = code) (owner : p.env.codeAt = p.env.owner)
    (busy : Gate.locked p.journal p.env.owner) (n : Nat) :
    let j := Send.entry p p.env.sender n
    Gate.locked j p.env.owner ∧ ∀ a, run j (Send.child p p.env.sender n) = some a →
      Gate.Covered p.env.owner j (Send.child p p.env.sender n) a :=
  h.shared.sendLocked img owner busy p.env.sender n

/-- The post-refund continuation reads the requested output from the original
    calldata. Both the token slot and the lock survive the callback. -/
theorem Certificate.refunded (img : image p = code) (owner : p.env.codeAt = p.env.owner)
    (busy : Gate.locked p.journal p.env.owner)
    (cpu : p.cpu = ⟨out.refund,[0,p.env.sender.val,p.env.value-x,0,0,0,0,x,to.val],m⟩)
    {a : Outcome} (ran : run (Send.entry p p.env.sender (p.env.value-x))
      (Send.child p p.env.sender (p.env.value-x)) = some a)
    (ok : a.exit.success = true) :
    let q := Send.proceed (Send.finish p p.env.sender (p.env.value-x) [x,to.val] a) [x,to.val]
    let r := next q 10 ⟨out.payToken,[read 32 (p.env.data.drop 4),x,x,to.val],m⟩ q.journal
    Gate.Linear q 10 r ∧ image r = code ∧ Gate.locked r.journal r.env.owner ∧
      (project r.journal r.env.owner).current = (project p.journal p.env.owner).current := by
  intro q r
  have imageQ : image q = code := (Send.image_eq ran [x,to.val]).trans img
  have stack : q.cpu = ⟨out.refund+5,[x,to.val],m⟩ := by
    change EVM.Frame.mk (p.cpu.pc+1+4) _ p.cpu.memory = _
    rw [cpu]
  have path := h.resume (Pure.input q.env) (context q.journal q.env)
    (project q.journal q.env.owner) x to.val m
  rw [←imageQ,←stack] at path
  refine ⟨?_,imageQ,?_,congrFun (Send.storage ran [x,to.val]) p.env.owner⟩
  · rw [show (Pure.input q.env).data = p.env.data from rfl] at path
    simpa only [r,applyStorage,next,patch_project] using Gate.Linear.storage (p:=q) path
  · obtain ⟨held,safe⟩ := h.refundLocked img owner busy (p.env.value-x)
    change Gate.locked (Send.finish p p.env.sender (p.env.value-x) [x,to.val] a).journal p.env.owner
    rw [Send.commit ok]
    change a.pending.ledger.state.transient p.env.owner 0 ≠ 0
    rw [(safe a ran).root.after.transient]
    exact held

/-- No token CALL on a failed or unmodeled ETH call, and no assumptions
    about the reply of either child. Remaining gas first pays for the
    refund result test, then for the continuation and ABI encoder. -/
def executeRefund (j : State) (p : Process) (token to : Address)
    (payToken perform gas ret x : Nat) :=
  let caller := p.env.sender
  let n := p.env.value - x
  let rest := [x,to.val]
  if Send.invalid p caller n then some (⟨j,.exception,0,p.observations⟩ : Outcome)
  else if Send.denied p n then Send.settle j (Send.declined p caller n rest) rest false
  else (run (Send.entry p caller n) (Send.child p caller n)).bind fun a =>
    let u := Send.finish p caller n rest a
    if a.exit.success then
      let q := Send.proceed u rest
      let amount := read 32 (p.env.data.drop 4)
      let tail := [amount,x,x,to.val]
      let r := next q 10 ⟨payToken,tail,p.cpu.memory⟩ q.journal
      if u.env.gas < 16 then some ⟨j,.exception,0,u.observations⟩
      else if q.env.gas < 80 then some ⟨j,.exception,0,q.observations⟩
      else invoke j (packed r perform ret amount x x to) gas token (.transfer to amount) ret tail
    else Send.settle j u rest false

omit h in
private theorem runPaid {u v : Process} {g : Nat} (path : Gate.Linear u g v)
    (j : State) {receipt : Option Outcome} (result : eval j v = receipt) :
    eval j u = if u.env.gas < g then some ⟨j,.exception,0,u.observations⟩ else receipt := by
  split
  · exact path.low (by assumption) j
  next enough => exact (path.paid (Nat.le_of_not_lt enough) j).trans result

private theorem Certificate.afterResume {q r : Process}
    (path : Gate.Linear q 10 r) (img : image r = code)
    (cpu : r.cpu = ⟨out.payToken,[x,y,y,to.val],m⟩) (len : m.length = 64)
    (fit : x < 2^256) (slot : (project r.journal r.env.owner).current 0 = token.val) (j : State) :
    eval j q = if q.env.gas < 80 then some ⟨j,.exception,0,q.observations⟩
      else invoke j (packed r perform tokenPaid x y y to) gas token (.transfer to x)
        tokenPaid [x,y,y,to.val] := by
  have pack := path.trans (h.prepare img cpu len)
  exact runPaid pack j (h.shared.checked (p := packed r perform tokenPaid x y y to)
    (r := .transfer to x) (tail := [x,y,y,to.val]) img rfl fit slot (by simp) h.valid j)

theorem Certificate.refundRun (img : image p = code) (owner : p.env.codeAt = p.env.owner)
    (busy : Gate.locked p.journal p.env.owner)
    (cpu : p.cpu = ⟨out.refund,[0,p.env.sender.val,p.env.value-x,0,0,0,0,x,to.val],m⟩)
    (len : m.length = 64) (excess : x < p.env.value)
    (slot : (project p.journal p.env.owner).current 0 = token.val) (j : State) :
    eval j p = executeRefund j p token to out.payToken perform gas tokenPaid x := by
  obtain ⟨_,_,_,eq⟩ := h.refundChecked img cpu len excess j
  refine eq.trans ?_
  unfold executeRefund
  dsimp only
  split
  · rfl
  split
  · rfl
  cases ran : run (Send.entry p p.env.sender (p.env.value-x))
      (Send.child p p.env.sender (p.env.value-x)) with
  | none => rfl
  | some a =>
    cases ok : a.exit.success with
    | false => simp only [Option.bind_some,ok,Bool.false_eq_true,ite_false]
    | true =>
      let q := Send.proceed (Send.finish p p.env.sender (p.env.value-x) [x,to.val] a) [x,to.val]
      let amount := read 32 (p.env.data.drop 4)
      let r := next q 10 ⟨out.payToken,[amount,x,x,to.val],m⟩ q.journal
      obtain ⟨path,imageR,_,same⟩ := h.refunded img owner busy cpu ran ok
      have ready := h.afterResume (r:=r) (x:=amount) (y:=x) (to:=to) (token:=token)
        path imageR rfl len (read_lt 32 (p.env.data.drop 4)) ((congrFun same 0).trans slot) j
      simp only [Option.bind_some,ok,Send.settle,↓reduceIte,show p.cpu.memory = m by rw [cpu]]
      exact ite_congr rfl (fun _ => rfl) (fun _ => ready)

end FormalEVM.IR.Auto.ServicePayout

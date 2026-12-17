import FormalEVM.IR.Auto.ServicePriceLimits
import FormalEVM.IR.Auto.ServiceCollect
import FormalEVM.IR.Auto.ServicePerform

/-! The direct ETH payout sends to the saved recipient, not necessarily
    the caller. A successful send collects the sold tokens from the caller.
    Both interactions replay the same image, with the actual child results. -/
namespace FormalEVM.IR.Auto.ServicePayEth
open EVM World.Execution
open World hiding Bytes
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

def check (code : Bytes) (reject payEth perform sendEth collect ethPaid : Nat) : Bool :=
  Region.sees code payEth [.op 0x5b,.op 0x5f,.op 0x5f,.op 0x5f,.op 0x5f,
    .op 0x85,.op 0x88,.op 0x5f,.op 0xf1] &&
  decide (sendEth = payEth + 8) && ServicePayout.checkedSend code sendEth reject &&
  Region.sees code (sendEth+5) [.lit 2 ethPaid,.op 0x81,.lit 2 collect,.op 0x56] &&
  decide (collect ∈ jumpdests code ∧ ethPaid ∈ jumpdests code) &&
  ServiceCollect.check code collect perform

def saved (sold eth result : Nat) (to : Address) := [sold,eth,result,to.val]

def atCall (p : Process) (pc sold eth result : Nat) (to : Address) :=
  next p 17 ⟨pc,0::to.val::eth::0::0::0::0::saved sold eth result to,p.cpu.memory⟩ p.journal

def atTransfer (p : Process) (perform ret sold : Nat) (xs : List Nat) :=
  let r := Transfer.Request.transferFrom p.env.sender p.env.owner sold
  next p 68 ⟨perform,100::0::32::ret::xs,r.bytes⟩ p.journal

structure Certificate (code : Bytes) (queryAt reject exit : Nat)
    (locks : ServiceReserve.Sites) (sites : ServicePriceInputs.Sites) (out : ServicePriceLimits.Targets)
    (perform gas sendEth collect ethPaid : Nat) : Prop where
  limits : ServicePriceLimits.Certificate code queryAt reject exit locks sites out
  shared : ServicePayout.Shared code reject perform gas
  checked : check code reject out.payEth perform sendEth collect ethPaid = true

variable {code : Bytes} {queryAt reject exit : Nat} {locks sites out}
  {perform gas sendEth collect ethPaid : Nat} {p : Process} {token to : Address}
  {sold eth result : Nat} {m : Bytes}

local macro "walk_pay " steps:term,+ : tactic =>
  `(tactic| ($[refine ReadPath.first $steps (by decide) ?_]*))

theorem Certificate.prepare (h : Certificate code queryAt reject exit locks sites out perform gas sendEth collect ethPaid)
    (img : image p = code) (cpu : p.cpu = ⟨out.payEth,saved sold eth result to,m⟩)
    (mem : m.length = 64) :
    let q := atCall p sendEth sold eth result to
    Gate.Linear p 17 q ∧ Send.Site q to eth (saved sold eth result to) ∧
      Send.Guard (image q) q.cpu.pc reject := by
  have ok := h.checked
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨start,rfl⟩,guard⟩,_⟩,_⟩,_⟩ := ok
  simp only [Region.sees,Bool.and_eq_true,decide_eq_true_eq] at start
  obtain ⟨dest,a,b,c,d,e,f,g,call,_⟩ := start
  have memory : p.cpu.memory = m := by rw [cpu]
  intro q
  have same : image q = code := img
  refine ⟨?_,⟨?_,rfl,?_,by simp [saved]⟩,?_⟩
  · have path : ReadPath code (snapshot p) ⟨out.payEth,saved sold eth result to,m⟩ 17
        ⟨out.payEth+8,0::to.val::eth::0::0::0::0::saved sold eth result to,m⟩ := by
      unfold saved
      walk_pay ReadPath.dest dest (by simp), ReadPath.zero a (by simp),
        ReadPath.zero b (by simp), ReadPath.zero c (by simp), ReadPath.zero d (by simp),
        ReadPath.dup6 e (by simp), ReadPath.dup9 f (by simp), ReadPath.zero g (by simp)
      exact ReadPath.refl _
    unfold q atCall
    rw [memory]
    exact path p img rfl cpu
  · rw [opcode,same]; exact call
  · change p.cpu.memory.length % 32 = 0
    rw [memory,mem]
  · rw [same]
    exact ServicePayout.send guard h.shared.gate

/-- The saved amount, not the ETH amount or the price result, is copied
    into the request. The saved return points to the original continuation. -/
theorem Certificate.toCollect (h : Certificate code queryAt reject exit locks sites out perform gas sendEth collect ethPaid)
    (img : image p = code) (cpu : p.cpu = ⟨sendEth+5,saved sold eth result to,m⟩) :
    Gate.Linear p 17 (next p 17 ⟨collect,sold::ethPaid::saved sold eth result to,m⟩ p.journal) := by
  have ok := h.checked
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_,jump⟩,valid,_⟩,_⟩ := ok
  simp only [Region.sees,Bool.and_eq_true,decide_eq_true_eq] at jump
  obtain ⟨⟨a,x⟩,b,⟨c,y⟩,j,_⟩ := jump
  let xs := saved sold eth result to
  have path : ReadPath code (snapshot p) ⟨sendEth+5,xs,m⟩ 17 ⟨collect,sold::ethPaid::xs,m⟩ := by
    unfold xs saved
    walk_pay ReadPath.push2 _ a x (by simp), ReadPath.dup2 b (by simp),
      ReadPath.push2 _ c y (by simp), ReadPath.jump j valid (by simp)
    exact ReadPath.refl _
  exact path p img rfl cpu

theorem Certificate.transfer (h : Certificate code queryAt reject exit locks sites out perform gas sendEth collect ethPaid)
    (img : image p = code) (cpu : p.cpu = ⟨sendEth+5,saved sold eth result to,m⟩)
    (mem : m.length = 64) :
    Gate.Linear p 68 (atTransfer p perform ethPaid sold (saved sold eth result to)) := by
  let xs := saved sold eth result to
  let q := next p 17 ⟨collect,sold::ethPaid::xs,m⟩ p.journal
  have before := h.toCollect img cpu
  have collector := (Bool.and_eq_true_iff.mp h.checked).2
  have after := ServiceCollect.prepared (p:=q) (n:=sold) (xs:=ethPaid::xs) collector img rfl mem (by simp [xs,saved])
  simpa only [q,atTransfer,next,Nat.sub_sub] using before.trans after

def charge (j : State) (p : Process) (token : Address) (perform gas ret sold : Nat) (xs : List Nat) :=
  if p.env.gas < 68 then some (⟨j,.exception,0,p.observations⟩ : Outcome)
  else ServicePayout.invoke j (atTransfer p perform ret sold xs) gas token
    (.transferFrom p.env.sender p.env.owner sold) ret xs

theorem Certificate.charged (h : Certificate code queryAt reject exit locks sites out perform gas sendEth collect ethPaid)
    (img : image p = code) (cpu : p.cpu = ⟨sendEth+5,saved sold eth result to,m⟩)
    (mem : m.length = 64) (fit : sold < 2^256)
    (slot : (project p.journal p.env.owner).current 0 = token.val) (j : State) :
    eval j p = charge j p token perform gas ethPaid sold (saved sold eth result to) := by
  have path := h.transfer img cpu mem
  unfold charge
  split
  · exact path.low (by assumption) j
  next enough =>
    rw [path.paid (Nat.le_of_not_lt enough) j]
    have ok := h.checked
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact h.shared.checked (r:=.transferFrom p.env.sender p.env.owner sold)
      (p:=atTransfer p perform ethPaid sold (saved sold eth result to))
      (tail:=saved sold eth result to) img rfl fit slot (by simp [saved]) ok.1.2.2 j

/-- Continue a guarded ETH send only on a funded success. The continuation
    uses the actual child result, journal, observations and remaining gas. -/
def sendThen (j : State) (q : Process) (to : Address) (eth : Nat) (rest : List Nat)
    (k : Process → Option Outcome) :=
  if Send.invalid q to eth then some ⟨j,.exception,0,q.observations⟩
  else if Send.denied q eth then Send.settle j (Send.declined q to eth rest) rest false
  else (run (Send.entry q to eth) (Send.child q to eth)).bind fun a =>
    let u := Send.finish q to eth rest a
    if a.exit.success then
      if u.env.gas < 16 then some ⟨j,.exception,0,u.observations⟩
      else k (Send.proceed u rest)
    else Send.settle j u rest false

theorem sendThenChecked {rest : List Nat}
    (site : Send.Site p to eth rest) (guard : Send.Guard (image p) p.cpu.pc reject)
    (j : State) (k : Process → Option Outcome)
    (cont : ∀ a, World.Execution.run (Send.entry p to eth) (Send.child p to eth) = some a →
      a.exit.success = true → let q := Send.proceed (Send.finish p to eth rest a) rest
      eval j q = k q) : eval j p = sendThen j p to eth rest k := by
  rw [site.checked guard j, sendThen]
  split
  · rfl
  split
  · rfl
  cases ran : World.Execution.run (Send.entry p to eth) (Send.child p to eth) with
  | none => rfl
  | some a =>
    cases ok : a.exit.success with
    | false => simp only [Option.bind_some,ok,Bool.false_eq_true,ite_false]
    | true =>
      simp only [Option.bind_some,ok,Send.settle,↓reduceIte]
      rw [cont a ran ok]

def payThen (j : State) (p : Process) (to : Address) (sendEth sold eth result : Nat)
    (k : Process → Option Outcome) :=
  if p.env.gas < 17 then some (⟨j,.exception,0,p.observations⟩ : Outcome)
  else sendThen j (atCall p sendEth sold eth result to) to eth (saved sold eth result to) k

/-- The stipend-limited recipient can only reach a continuation with the
    same token slot, saved stack, memory size and static flag. -/
theorem Certificate.payThenChecked (h : Certificate code queryAt reject exit locks sites out perform gas sendEth collect ethPaid)
    (img : image p = code) (cpu : p.cpu = ⟨out.payEth,saved sold eth result to,m⟩)
    (mem : m.length = 64) (slot : (project p.journal p.env.owner).current 0 = token.val)
    (j : State) (k : Process → Option Outcome)
    (cont : ∀ b : Process, image b = code →
      b.cpu = ⟨sendEth+5,saved sold eth result to,p.cpu.memory⟩ → p.cpu.memory.length = 64 →
      (project b.journal b.env.owner).current 0 = token.val → b.env.readOnly = p.env.readOnly →
      eval j b = k b) :
    eval j p = payThen j p to sendEth sold eth result k := by
  let rest := saved sold eth result to
  obtain ⟨path,site,guard⟩ := h.prepare img cpu mem
  unfold payThen
  split
  · exact path.low (by assumption) j
  next enough =>
    rw [path.paid (Nat.le_of_not_lt enough) j]
    refine sendThenChecked site guard j _ ?_
    intro a ran _ b
    have same : image b = code := (Send.image_eq ran rest).trans img
    have keep : (project b.journal b.env.owner).current 0 = token.val :=
      (congrFun (congrFun (Send.storage ran rest) p.env.owner) 0).trans slot
    have size : p.cpu.memory.length = 64 := by rw [cpu]; exact mem
    exact cont b same rfl size keep rfl

def execute (j : State) (p : Process) (token to : Address)
    (perform gas sendEth ethPaid sold eth result : Nat) :=
  payThen j p to sendEth sold eth result fun b =>
    charge j b token perform gas ethPaid sold (saved sold eth result to)

/-- Exact across all budgets, refusals and child results. Collection can
    happen only after an accepted ETH call, on the actual post-call journal. -/
theorem Certificate.run (h : Certificate code queryAt reject exit locks sites out perform gas sendEth collect ethPaid)
    (img : image p = code) (cpu : p.cpu = ⟨out.payEth,saved sold eth result to,m⟩)
    (mem : m.length = 64) (fit : sold < 2^256)
    (slot : (project p.journal p.env.owner).current 0 = token.val) (j : State) :
    eval j p = execute j p token to perform gas sendEth ethPaid sold eth result := by
  refine h.payThenChecked img cpu mem slot j _ ?_
  exact fun _ same back size keep _ => h.charged same back size fit keep j

/-- Both requests and the two callback intervals are tied to the same stack.
    The ETH callee may differ from the account that supplied the tokens. -/
theorem Certificate.bound (h : Certificate code queryAt reject exit locks sites out perform gas sendEth collect ethPaid)
    (img : image p = code) (owner : p.env.codeAt = p.env.owner)
    (busy : Gate.locked p.journal p.env.owner)
    (cpu : p.cpu = ⟨out.payEth,saved sold eth result to,m⟩)
    (mem : m.length = 64) (fit : sold < 2^256)
    (slot : (project p.journal p.env.owner).current 0 = token.val) :
    let q := atCall p sendEth sold eth result to
    let rest := saved sold eth result to
    let pay := Send.child q to eth
    Gate.Linear p 17 q ∧ Send.Site q to eth rest ∧
    Market.Request.Binds q (Exchange.Payment.request to eth) pay ∧ pay.gas = Send.grant eth ∧
    Gate.locked (Send.entry q to eth) p.env.owner ∧
    ∀ a, World.Execution.run (Send.entry q to eth) pay = some a →
      Gate.Covered p.env.owner (Send.entry q to eth) pay a ∧
      (a.exit.success = true →
        let b := Send.proceed (Send.finish q to eth rest a) rest
        let start := atTransfer b perform ethPaid sold rest
        let r := Transfer.Request.transferFrom p.env.sender p.env.owner sold
        let xs := ethPaid::rest
        let u := ServicePayout.ready start gas token r xs
        Gate.Linear b 68 start ∧ Gate.Linear start (ServicePayout.cost start) u ∧
        Transfer.Site u token r xs ∧ Market.Request.Binds u (Market.Request.write token r)
          (Transfer.child u token r) ∧ Gate.locked (Transfer.entry u token) p.env.owner ∧
        ∀ receipt, World.Execution.run (Transfer.entry u token) (Transfer.child u token r) = some receipt →
          Gate.Covered p.env.owner (Transfer.entry u token) (Transfer.child u token r) receipt ∧
          Gate.Interval u (Transfer.finish u token r xs receipt)) := by
  intro q rest pay
  obtain ⟨path,site,_⟩ := h.prepare img cpu mem
  obtain ⟨bound,grant⟩ := Market.Request.payment q to eth
  obtain ⟨held,safe⟩ := h.shared.sendLocked (p:=q) img owner busy to eth
  refine ⟨path,site,bound,grant,held,?_⟩
  intro a ran
  refine ⟨safe a ran,?_⟩
  intro ok b start r xs u
  have same : image b = code := (Send.image_eq ran rest).trans img
  have keep : (project b.journal b.env.owner).current 0 = token.val :=
    (congrFun (congrFun (Send.storage ran rest) p.env.owner) 0).trans slot
  have size : p.cpu.memory.length = 64 := by rw [cpu]; exact mem
  have locked : Gate.locked b.journal p.env.owner := by
    change Gate.locked (Send.finish q to eth rest a).journal p.env.owner
    rw [Send.commit ok]
    change a.pending.ledger.state.transient q.env.owner 0 ≠ 0
    rw [(safe a ran).root.after.transient]
    exact held
  obtain ⟨load,transfer⟩ := h.shared.prepared (p:=start) (r:=r) (xs:=xs)
    same rfl fit keep (by simp [xs,rest,saved])
  refine ⟨h.transfer (p:=b) (to:=to) (sold:=sold) (eth:=eth) (result:=result) same rfl size,
    load,transfer,Market.Request.transfer u token fit,locked,?_⟩
  intro receipt completed
  exact h.shared.transferLocked (p:=u) same owner locked completed xs

end FormalEVM.IR.Auto.ServicePayEth

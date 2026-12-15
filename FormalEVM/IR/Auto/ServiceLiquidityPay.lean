import FormalEVM.IR.Auto.ServicePayEth
import FormalEVM.IR.Auto.ServiceLiquidityLogs

/-! Two payouts and their LP receipt on the same execution. Start exactly
    at CALL, retaining the stack tail chosen by the preceding storage path. -/
namespace FormalEVM.IR.Auto.ServiceLiquidityPay
open EVM World.Execution
open World hiding Bytes
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

def check (code : Bytes) (reject perform refund payout removed : Nat) : Bool :=
  decide ((code[refund]?.getD 0).toNat = 0xf1) &&
  ServicePayout.checkedSend code refund reject &&
  Region.sees code (refund+5) [.lit 2 removed,.op 0x33,.op 0x83,.lit 2 payout,.op 0x56] &&
  decide (payout ∈ jumpdests code) && ServiceCollect.payout code payout perform

structure Certificate (raw : List Nat) (deps : DSL.Service.Imports) (code : Bytes)
    (reject perform gas refund payout issued removed done reply : Nat) : Prop where
  logs : ServiceLiquidityLogs.Certificate raw deps code issued removed done reply
  shared : ServicePayout.Shared code reject perform gas
  checked : check code reject perform refund payout removed = true

variable {raw : List Nat} {deps : DSL.Service.Imports} {code : Bytes}
  {reject perform gas refund payout issued removed done reply : Nat}
  {p : Process} {token : Address} {eth tokens : Nat} {xs : List Nat} {m : Bytes}

def atTransfer (p : Process) (perform ret tokens : Nat) (rest : List Nat) :=
  let r := Transfer.Request.transfer p.env.sender tokens
  next p 68 ⟨perform,68::0::32::ret::rest,r.bytes⟩ p.journal

private theorem dup4 {d : Snapshot} {pc a b c n : Nat}
    (op : (code[pc]?.getD 0).toNat = 0x83) (room : (n::a::b::c::n::xs).length ≤ 1024) :
    ReadPath code d ⟨pc,a::b::c::n::xs,m⟩ 3 ⟨pc+1,n::a::b::c::n::xs,m⟩ :=
  ReadPath.one (by simp only [EVM.step,op] <;> rfl) ⟨by decide,room⟩

variable (h : Certificate raw deps code reject perform gas refund payout issued removed done reply)
include h

theorem Certificate.payment (img : image p = code)
    (cpu : p.cpu = ⟨refund,0::p.env.sender.val::eth::0::0::0::0::eth::tokens::xs,m⟩)
    (mem : m.length = 64) (room : xs.length ≤ 1014) :
    Send.Site p p.env.sender eth (eth::tokens::xs) ∧ Send.Guard (image p) p.cpu.pc reject := by
  have ok := h.checked
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨⟨?_,by rw [cpu],?_,by simp; omega⟩,?_⟩
  · rw [opcode,img,cpu]; exact ok.1.1.1.1
  · rw [cpu]; exact mem ▸ (by decide : 64 % 32 = 0)
  · rw [img,cpu]; exact ServicePayout.send ok.1.1.1.2 h.shared.gate

theorem Certificate.transfer (img : image p = code)
    (cpu : p.cpu = ⟨refund+5,eth::tokens::xs,m⟩) (mem : m.length = 64)
    (room : xs.length ≤ 1014) :
    Gate.Linear p 68 (atTransfer p perform removed tokens (eth::tokens::xs)) := by
  have ok := h.checked
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_,jump⟩,valid⟩,paid⟩ := ok
  simp only [Region.sees,Bool.and_eq_true,decide_eq_true_eq] at jump
  obtain ⟨⟨a,x⟩,b,c,⟨d,y⟩,j,_⟩ := jump
  let rest := removed::eth::tokens::xs
  let q := next p 19 ⟨payout,tokens::p.env.sender.val::rest,m⟩ p.journal
  have path : ReadPath code (snapshot p) ⟨refund+5,eth::tokens::xs,m⟩ 19
      ⟨payout,tokens::p.env.sender.val::rest,m⟩ := by
    refine ReadPath.first (ReadPath.push2 _ a x (by simp; omega)) (by decide) ?_
    refine ReadPath.first (ReadPath.caller b (by simp; omega)) (by decide) ?_
    refine ReadPath.first (dup4 c (by simp; omega)) (by decide) ?_
    refine ReadPath.first (ReadPath.push2 _ d y (by simp; omega)) (by decide) ?_
    refine ReadPath.first (ReadPath.jump j valid (by simp; omega)) (by decide) ?_
    exact ReadPath.refl _
  have before : Gate.Linear p 19 q := path p img rfl cpu
  have after := ServiceCollect.paid (p:=q) (n:=tokens) (to:=p.env.sender) (xs:=rest)
    paid img rfl mem (by simp [rest]; omega)
  simpa only [q,atTransfer,next,Nat.sub_sub] using before.trans after

open ServiceLiquidityLogs in
def receipt (raw : List Nat) (deps : DSL.Service.Imports) (code : Bytes)
    (removed eth tokens : Nat) (j : State) (p : Process) :=
  Gate.finalResult j p (removeFee raw deps code removed)
    (recordedPair p ⟨ServiceCompletion.event raw deps "RemoveLiquidity",[p.env.sender.val,eth,tokens]⟩
      ⟨transfer,[p.env.sender.val,0,read 32 (p.env.data.drop 4)]⟩)
    (.returned (write 32 eth ++ write 32 tokens))

def payToken (raw : List Nat) (deps : DSL.Service.Imports) (code : Bytes)
    (perform gas removed eth tokens : Nat) (xs : List Nat) (j : State) (token : Address) (p : Process) :=
  let rest := eth::tokens::xs
  if p.env.gas < 68 then some (⟨j,.exception,0,p.observations⟩ : Outcome)
  else ServicePayout.invokeThen j (atTransfer p perform removed tokens rest) gas token
    (.transfer p.env.sender tokens) removed rest (receipt raw deps code removed eth tokens j)

theorem Certificate.paid (img : image p = code)
    (cpu : p.cpu = ⟨refund+5,eth::tokens::xs,m⟩) (mem : m.length = 64)
    (room : xs.length ≤ 1014) (fit : tokens < 2^256)
    (slot : (project p.journal p.env.owner).current 0 = token.val)
    (rw : p.env.readOnly = false) (j : State) :
    eval j p = payToken raw deps code perform gas removed eth tokens xs j token p := by
  let start := atTransfer p perform removed tokens (eth::tokens::xs)
  let r := Transfer.Request.transfer p.env.sender tokens
  have width : (removed::eth::tokens::xs).length ≤ 1017 := by simp; omega
  have path := h.transfer img cpu mem room
  unfold payToken
  dsimp only
  split
  · exact path.low (by assumption) j
  next enough =>
    rw [path.paid (Nat.le_of_not_lt enough) j]
    refine (h.shared.checked (p:=start) (r:=r) (tail:=eth::tokens::xs) img rfl fit slot width
      h.logs.destinations.2 j).trans (ServicePayout.continued ?_)
    intro q a ran _ b
    have site := (h.shared.prepared (p:=start) (r:=r) img rfl fit slot width).2
    have same : image b = code := (Transfer.image_eq ran (removed::eth::tokens::xs)).trans img
    have len : 96 ≤ b.cpu.memory.length := by
      change 96 ≤ (Transfer.memory q a.exit).length
      rw [site.memory_length]
      change 96 ≤ 32 * EVM.words r.bytes.length
      rw [Transfer.Request.bytes_length]
      change 96 ≤ 32 * EVM.words 68
      decide
    exact h.logs.remove (p:=b) (eth:=eth) (tokens:=tokens) (xs:=xs) (m:=b.cpu.memory)
      same rfl (by omega) len rw j

/-- No oracle for either call: failures, missing receipts, successful
    observations and end state are computed from the two actual children. -/
theorem Certificate.run (img : image p = code)
    (cpu : p.cpu = ⟨refund,0::p.env.sender.val::eth::0::0::0::0::eth::tokens::xs,m⟩)
    (mem : m.length = 64) (room : xs.length ≤ 1014) (fit : tokens < 2^256)
    (slot : (project p.journal p.env.owner).current 0 = token.val)
    (rw : p.env.readOnly = false) (j : State) :
    eval j p = ServicePayEth.sendThen j p p.env.sender eth (eth::tokens::xs)
      (payToken raw deps code perform gas removed eth tokens xs j token) := by
  obtain ⟨site,guard⟩ := h.payment img cpu mem room
  refine ServicePayEth.sendThenChecked site guard j _ ?_
  intro a ran _ b
  have same : image b = code := (Send.image_eq ran (eth::tokens::xs)).trans img
  have keep : (project b.journal b.env.owner).current 0 = token.val :=
    (congrFun (congrFun (Send.storage ran (eth::tokens::xs)) p.env.owner) 0).trans slot
  have size : p.cpu.memory.length = 64 := by rw [cpu]; exact mem
  have pc : p.cpu.pc = refund := by rw [cpu]
  refine h.paid (p:=b) (m:=p.cpu.memory) same ?_ size room fit keep rw j
  rw [←pc]
  rfl

/-- The same caller receives both assets. Each actual child is covered by
    the gate, including the second call on the journal returned by the first. -/
theorem Certificate.bound (img : image p = code) (owner : p.env.codeAt = p.env.owner)
    (busy : Gate.locked p.journal p.env.owner)
    (cpu : p.cpu = ⟨refund,0::p.env.sender.val::eth::0::0::0::0::eth::tokens::xs,m⟩)
    (mem : m.length = 64) (room : xs.length ≤ 1014) (fit : tokens < 2^256)
    (slot : (project p.journal p.env.owner).current 0 = token.val) :
    let to := p.env.sender
    let rest := eth::tokens::xs
    let pay := Send.child p to eth
    Send.Site p to eth rest ∧
    Market.Request.Binds p (Exchange.Payment.request to eth) pay ∧ pay.gas = Send.grant eth ∧
    Gate.locked (Send.entry p to eth) p.env.owner ∧
    ∀ a, World.Execution.run (Send.entry p to eth) pay = some a →
      Gate.Covered p.env.owner (Send.entry p to eth) pay a ∧
      (a.exit.success = true →
        let b := Send.proceed (Send.finish p to eth rest a) rest
        let start := atTransfer b perform removed tokens rest
        let r := Transfer.Request.transfer to tokens
        let stack := removed::rest
        let u := ServicePayout.ready start gas token r stack
        Gate.Linear b 68 start ∧ Gate.Linear start (ServicePayout.cost start) u ∧
        Transfer.Site u token r stack ∧ Market.Request.Binds u (Market.Request.write token r)
          (Transfer.child u token r) ∧ Gate.locked (Transfer.entry u token) p.env.owner ∧
        ∀ response, World.Execution.run (Transfer.entry u token) (Transfer.child u token r) = some response →
          Gate.Covered p.env.owner (Transfer.entry u token) (Transfer.child u token r) response ∧
          Gate.Interval u (Transfer.finish u token r stack response)) := by
  intro to rest pay
  obtain ⟨binds,grant⟩ := Market.Request.payment p to eth
  obtain ⟨held,safe⟩ := h.shared.sendLocked img owner busy to eth
  refine ⟨(h.payment img cpu mem room).1,binds,grant,held,?_⟩
  intro a ran
  refine ⟨safe a ran,?_⟩
  intro ok b start r stack u
  have same : image b = code := (Send.image_eq ran rest).trans img
  have keep : (project b.journal b.env.owner).current 0 = token.val :=
    (congrFun (congrFun (Send.storage ran rest) p.env.owner) 0).trans slot
  have size : p.cpu.memory.length = 64 := by rw [cpu]; exact mem
  have locked : Gate.locked b.journal p.env.owner := by
    change Gate.locked (Send.finish p to eth rest a).journal p.env.owner
    rw [Send.commit ok]
    change a.pending.ledger.state.transient p.env.owner 0 ≠ 0
    rw [(safe a ran).root.after.transient]
    exact held
  have pc : p.cpu.pc = refund := by rw [cpu]
  obtain ⟨load,site⟩ := h.shared.prepared (p:=start) (r:=r) (xs:=stack)
    same rfl fit keep (by simp [stack,rest]; omega)
  refine ⟨h.transfer (p:=b) (m:=p.cpu.memory) same ?_ size room,
    load,site,Market.Request.transfer u token fit,locked,?_⟩
  · rw [←pc]; rfl
  · intro response completed
    exact h.shared.transferLocked (p:=u) same owner locked completed stack

end FormalEVM.IR.Auto.ServiceLiquidityPay

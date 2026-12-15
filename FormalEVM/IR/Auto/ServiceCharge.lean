import FormalEVM.IR.Auto.ServicePayEth
import FormalEVM.IR.Auto.ServicePeerPayment

/-! A caller saves its return PC and an arbitrary stack beneath the amount.
    Only a complete true reply and a funded return jump enter the continuation.
    The collector and token call come from the same checked payout image. -/
namespace FormalEVM.IR.Auto.ServiceCharge
open EVM World.Execution
open World hiding Bytes
set_option maxRecDepth 12000
set_option maxHeartbeats 500000

structure Certificate (code : Bytes) (reject collect perform gas : Nat) : Prop where
  collector : ServiceCollect.check code collect perform = true
  shared : ServicePayout.Shared code reject perform gas

variable {code : Bytes} {reject collect perform gas ret sold : Nat} {p q : Process}
  {token : Address} {tail : List Nat} {m : Bytes}

theorem certify {queryAt exit locks sites out sendEth paid}
    (h : ServicePayEth.Certificate code queryAt reject exit locks sites out perform gas
      sendEth collect paid) : Certificate code reject collect perform gas :=
  ⟨(Bool.and_eq_true_iff.mp h.checked).2,h.shared⟩

def request (p : Process) (sold : Nat) :=
  Transfer.Request.transferFrom p.env.sender p.env.owner sold

def packed (p : Process) (perform ret sold : Nat) (tail : List Nat) :=
  next p 51 ⟨perform,100::0::32::ret::tail,(request p sold).bytes⟩ p.journal

def ready (p : Process) (perform gas ret sold : Nat) (token : Address) (tail : List Nat) :=
  ServicePayout.ready (packed p perform ret sold tail) gas token (request p sold) (ret::tail)

/-- Keep the successful receipt and the actual post-CALL journal available
    to the next verifier, including the original frame's saved stack. -/
def Returned (q : Process) (token : Address) (r : Transfer.Request) (ret : Nat)
    (tail : List Nat) (b : Process) : Prop :=
  ∃ a, run (Transfer.entry q token) (Transfer.child q token r) = some a ∧
    Wire.decode .bool a.exit = .value 1 ∧
    let u := Transfer.finish q token r (ret::tail) a
    49 ≤ u.env.gas ∧ b = Gate.back u ret tail 49

abbrev Continuation := Process → Option Outcome

def outcome (j : State) (p : Process) (perform gas ret sold : Nat) (token : Address)
    (tail : List Nat) (cont : Continuation) : Option Outcome :=
  let start := packed p perform ret sold tail
  let q := ready p perform gas ret sold token tail
  let r := request p sold
  if p.env.gas < 51 then some ⟨j,.exception,0,p.observations⟩
  else if start.env.gas < ServicePayout.cost start then some ⟨j,.exception,0,start.observations⟩
  else if q.env.gas < Transfer.fee q token then some ⟨j,.exception,0,q.observations⟩
  else if q.journal.depth+1 > 1024 then Gate.rejected j (Transfer.declined q token r (ret::tail)) 46
  else (run (Transfer.entry q token) (Transfer.child q token r)).bind fun a =>
    let u := Transfer.finish q token r (ret::tail) a
    if Wire.decode .bool a.exit = .value 1 then
      if u.env.gas < 49 then some ⟨j,.exception,0,u.observations⟩
      else cont (Gate.back u ret tail 49)
    else Gate.rejected j u 46

theorem Certificate.eval (h : Certificate code reject collect perform gas)
    (img : image p = code) (cpu : p.cpu = ⟨collect,sold::ret::tail,m⟩)
    (mem : m.length = 64) (fit : sold < 2^256)
    (slot : (project p.journal p.env.owner).current 0 = token.val)
    (width : (ret::tail).length ≤ 1017) (valid : ret ∈ jumpdests code)
    (j : State) (cont : Continuation)
    (resume : ∀ b, Returned (ready p perform gas ret sold token tail) token (request p sold)
      ret tail b → World.Execution.eval j b = cont b) :
    eval j p = outcome j p perform gas ret sold token tail cont := by
  have path : Gate.Linear p 51 (packed p perform ret sold tail) :=
    ServiceCollect.prepared h.collector img cpu mem width
  unfold outcome
  dsimp only
  split
  · exact path.low (by assumption) j
  next enough =>
    rw [path.paid (Nat.le_of_not_lt enough) j,
      h.shared.checked (p := packed p perform ret sold tail) (r := request p sold)
        img rfl fit slot width valid j]
    unfold ServicePayout.invoke ready
    dsimp only
    split
    · rfl
    split
    · rfl
    split
    · rfl
    unfold ready at resume
    generalize ServicePayout.ready (packed p perform ret sold tail) gas token (request p sold)
      (ret::tail) = q at resume ⊢
    cases ran : run (Transfer.entry q token) (Transfer.child q token (request p sold)) with
    | none => rfl
    | some a =>
      simp only [Option.bind_some,Gate.settle,decide_eq_true_eq]
      split
      next ok =>
        split
        · rfl
        next paid => exact resume _ ⟨a,ran,ok,Nat.le_of_not_lt paid,rfl⟩
      · rfl

/-- Execute an arbitrary return point without replacing its semantics. -/
theorem Certificate.checked (h : Certificate code reject collect perform gas)
    (img : image p = code) (cpu : p.cpu = ⟨collect,sold::ret::tail,m⟩)
    (mem : m.length = 64) (fit : sold < 2^256)
    (slot : (project p.journal p.env.owner).current 0 = token.val)
    (width : (ret::tail).length ≤ 1017) (valid : ret ∈ jumpdests code) (j : State) :
    World.Execution.eval j p =
      outcome j p perform gas ret sold token tail (World.Execution.eval j) :=
  h.eval img cpu mem fit slot width valid j _ (fun _ _ => rfl)

/-- Closed hook over the entire child execution, including nested reads.
    The transfer uses the current frame's sender and the contract owner. -/
theorem Certificate.bound (h : Certificate code reject collect perform gas)
    (img : image p = code) (owner : p.env.codeAt = p.env.owner)
    (busy : Gate.locked p.journal p.env.owner)
    (cpu : p.cpu = ⟨collect,sold::ret::tail,m⟩)
    (mem : m.length = 64) (fit : sold < 2^256)
    (slot : (project p.journal p.env.owner).current 0 = token.val)
    (width : (ret::tail).length ≤ 1017) :
    let start := packed p perform ret sold tail
    let r := request p sold
    let q := ready p perform gas ret sold token tail
    Gate.Linear p 51 start ∧ Gate.Linear start (ServicePayout.cost start) q ∧
    Transfer.Site q token r (ret::tail) ∧ Market.Request.Binds q (Market.Request.write token r)
      (Transfer.child q token r) ∧ Gate.locked (Transfer.entry q token) p.env.owner ∧
    ∀ a, run (Transfer.entry q token) (Transfer.child q token r) = some a →
      Gate.Covered p.env.owner (Transfer.entry q token) (Transfer.child q token r) a ∧
      Gate.Interval q (Transfer.finish q token r (ret::tail) a) := by
  intro start r q
  obtain ⟨path,site⟩ := h.shared.prepared (p := start) (r := r) img rfl fit slot width
  refine ⟨ServiceCollect.prepared h.collector img cpu mem width,path,site,
    Market.Request.transfer q token fit,busy,?_⟩
  intro a ran
  exact h.shared.transferLocked (p := q) img owner busy ran _

/-- A paid, accepted receipt returns to the exact requested PC. The gate
    stays closed across the jump and the caller's frame is unchanged except
    for gas. This also holds when the peer address aliases another role. -/
theorem Certificate.returned (h : Certificate code reject collect perform gas)
    {r : Transfer.Request} {b : Process}
    (img : image q = code) (owner : q.env.codeAt = q.env.owner)
    (busy : Gate.locked q.journal q.env.owner) (ok : Returned q token r ret tail b) :
    b.cpu.pc = ret ∧ b.cpu.stack = tail ∧ image b = code ∧
    b.env = {q.env with gas := b.env.gas} ∧ Gate.locked b.journal b.env.owner ∧
    Gate.Interval q b := by
  obtain ⟨a,ran,_,_,rfl⟩ := ok
  have interval := (h.shared.transferLocked img owner busy ran (ret::tail)).2
  exact ⟨rfl,rfl,(Transfer.image_eq ran (ret::tail)).trans img,rfl,interval.held busy,
    interval.owner,interval.intact,interval.history⟩

open Market.Peer (Mode)
open ServicePeerPayment (site)

def amount (p : Process) : Mode → Nat
  | .input => read 32 (p.env.data.drop 4)
  | .output sold => sold

/-- On exact input the charge comes from calldata. On exact output the
    calculated token charge is saved below the return PC. In both cases
    the peer is called only on a successful, funded transferFrom return. -/
theorem Certificate.routed (h : Certificate code reject collect perform gas)
    {paid left right} (payment : ServicePeerPayment.Certificate code reject paid left right)
    (mode : Mode) (value : Nat) (peer recipient : Address)
    (img : image p = code)
    (cpu : p.cpu = ⟨collect,amount p mode :: (site left right mode).collected ::
      mode.stack value peer recipient [],m⟩)
    (mem : m.length = 64) (fit : amount p mode < 2^256)
    (slot : (project p.journal p.env.owner).current 0 = token.val) (j : State) :
    World.Execution.eval j p = outcome j p perform gas (site left right mode).collected (amount p mode) token
      (mode.stack value peer recipient []) (fun b =>
        ServicePeerPayment.outcome j b (site left right mode) paid mode value peer recipient) := by
  have ok := payment.checked mode
  simp only [ServicePeerPayment.check,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine h.eval img cpu mem fit slot (by cases mode <;> simp [Mode.stack, Mode.words])
    ok.1.1.2.1 j _ ?_
  intro b receipt
  obtain ⟨a,ran,_,_,rfl⟩ := receipt
  refine payment.eval mode ?_ rfl rfl j
  exact (Transfer.image_eq ran ((site left right mode).collected ::
    mode.stack value peer recipient [])).trans img

end FormalEVM.IR.Auto.ServiceCharge

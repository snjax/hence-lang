import FormalEVM.IR.Auto.ServiceCharge
import FormalEVM.IR.Auto.ServiceCompletion

/-! Compose the metered peer call with event emission, gate release and the
    ABI return. No behavior is required of the token or peer. The parent must
    be writable for LOG and TSTORE. Unsupported children still give none. -/
namespace FormalEVM.IR.Auto
open EVM World.Execution
open World hiding Bytes
open Market.Peer (Mode)
set_option maxRecDepth 12000
set_option maxHeartbeats 500000

/-- Replace a CALL continuation on actual, full-word returns. Unlike
    the one-word ABI guarantee, the whole paid scratch area survives CALL. -/
theorem CallWord.invoke_congr {q : Process} {target : Address} {value : Nat}
    {args : Bytes} {xs : List Nat} (site : PeerCall.Site q target value args xs)
    (j : State) (k k' : StaticWord.Continuation)
    (same : ∀ p x, CallWord.Received q p xs x → q.cpu.memory.length ≤ p.cpu.memory.length →
      k p x = k' p x) :
    CallWord.invoke j q target value args xs k = CallWord.invoke j q target value args xs k' := by
  unfold CallWord.invoke
  split
  · rfl
  split
  · rfl
  cases ran : run (PeerCall.entry q target value) (PeerCall.child q target value args) with
  | none => rfl
  | some a =>
    simp only [Option.bind_some,StaticWord.settle]
    cases ok : PeerCall.result a.exit with
    | none => rfl
    | some x =>
      have mem : q.cpu.memory.length ≤ (StaticRead.memory q a.exit).length := by
        rw [StaticRead.memory_length site.room]
        exact StaticRead.padded q
      simp only [same _ x (CallWord.received site ran ok) mem]

namespace ServicePeerCompletion
open ServicePeerPayment (ready site charge)

def result (x : Nat) : Mode → Nat
  | .input => x
  | .output sold => sold

/-- The peer word is the return value for exact input. With exact output,
    it is checked for ABI width but the return value is the saved charge. -/
def receipt (j : State) (code : Bytes) (paid : Nat) (ev : DSL.Event) (mode : Mode)
    (value : Nat) : StaticWord.Continuation := fun p x =>
  Gate.finalResult j p (charge mode + (3 + (ServiceEmit.block code (paid+2) ev).fee + 11 + 127))
    (ServiceCompletion.settled p ev (ServiceCharge.amount p mode) value)
    (.returned (write 32 (result x mode)))

def outcome (j : State) (p : Process) (s : ServicePeerPayment.Site) (code : Bytes)
    (paid : Nat) (ev : DSL.Event) (mode : Mode) (value : Nat) (peer recipient : Address) :=
  let q := ready p s mode value peer recipient
  if p.env.gas < mode.cost (Pure.input p.env) p.cpu.memory then some ⟨j,.exception,0,p.observations⟩
  else CallWord.invoke j q peer value (mode.data (Pure.input p.env) recipient)
    (mode.stack value peer recipient []) (receipt j code paid ev mode value)

variable {raw : List Nat} {deps : DSL.Service.Imports} {code : Bytes}
  {tokenPaid paid done reply : Nat} {p : Process}

theorem resume (completion : ServiceCompletion.Certificate raw deps code tokenPaid paid done reply)
    (mode : Mode) (value x : Nat) (peer recipient : Address)
    (img : image p = code) (mem : 96 ≤ p.cpu.memory.length) (rw : p.env.readOnly = false)
    (j : State) :
    ServicePeerPayment.continuation j paid mode value peer recipient p x =
    receipt j code paid (ServiceCompletion.event raw deps "EthPurchase") mode value p x := by
  let b := next p (charge mode)
    ⟨paid,ServicePeerPayment.handoff (Pure.input p.env) value x peer recipient mode,
      p.cpu.memory⟩ p.journal
  have close := completion.eth (p := b) (sold := ServiceCharge.amount p mode) (bought := value)
    (v := result x mode) (xs := [peer.val,recipient.val]) (m := p.cpu.memory)
    img (by cases mode <;> rfl) (by simp) mem rw j
  unfold ServicePeerPayment.continuation receipt
  split
  · exact (ite_eq_left (by omega : p.env.gas < charge mode + _)).symm
  · rw [close]
    simp only [Gate.finalResult,b,next,Nat.sub_sub,
      show ∀ n, p.env.gas - charge mode < n ↔ p.env.gas < charge mode + n from by intro; omega]
    rfl

end ServicePeerCompletion

open ServicePeerPayment (site ready)
variable {raw : List Nat} {deps : DSL.Service.Imports} {code : Bytes}
  {tokenPaid paid done reply reject collect perform gas : Nat}
  {left right : ServicePeerPayment.Site} {p : Process} {m : Bytes}
  {value : Nat} {peer recipient token : Address}

/-- Pay an ABI-only peer and settle. Observations, including any nested
    calls, come from the actual child. Failure suppresses the final event. -/
theorem ServicePeerPayment.Certificate.complete
    (payment : ServicePeerPayment.Certificate code reject paid left right)
    (completion : ServiceCompletion.Certificate raw deps code tokenPaid paid done reply)
    (mode : Mode) (img : image p = code) (here : p.cpu.pc = (site left right mode).collected)
    (stack : p.cpu.stack = mode.stack value peer recipient [])
    (rw : p.env.readOnly = false) (j : State) :
    World.Execution.eval j p =
      ServicePeerCompletion.outcome j p (site left right mode) code paid
        (ServiceCompletion.event raw deps "EthPurchase") mode value peer recipient := by
  rw [payment.eval mode img here stack j]
  obtain ⟨_,call,_⟩ := ServicePeerPayment.prepared (payment.checked mode) payment.gate img here stack
  unfold ServicePeerPayment.outcome ServicePeerCompletion.outcome
  dsimp only
  split
  · rfl
  · refine CallWord.invoke_congr call j _ _ ?_
    intro b x received preserved
    refine ServicePeerCompletion.resume completion mode value x peer recipient
      (received.code.trans img) (Nat.le_trans ?_ preserved) ?_ j
    · simp only [ready,next,List.length_append,Mode.length]
      omega
    · rw [received.frame]
      exact rw

/-- The combined collector and peer invocation ends in the ABI result.
    Exact input and output share the checked receipt and the same event. -/
theorem ServiceCharge.Certificate.routedComplete
    (h : ServiceCharge.Certificate code reject collect perform gas)
    (payment : ServicePeerPayment.Certificate code reject paid left right)
    (completion : ServiceCompletion.Certificate raw deps code tokenPaid paid done reply)
    (mode : Mode) (value : Nat) (peer recipient : Address)
    (img : image p = code)
    (cpu : p.cpu = ⟨collect,ServiceCharge.amount p mode :: (site left right mode).collected ::
      mode.stack value peer recipient [],m⟩)
    (mem : m.length = 64) (fit : ServiceCharge.amount p mode < 2^256)
    (slot : (project p.journal p.env.owner).current 0 = token.val)
    (rw : p.env.readOnly = false) (j : State) :
    World.Execution.eval j p =
      ServiceCharge.outcome j p perform gas (site left right mode).collected
        (ServiceCharge.amount p mode) token (mode.stack value peer recipient []) (fun b =>
          ServicePeerCompletion.outcome j b (site left right mode) code paid
            (ServiceCompletion.event raw deps "EthPurchase") mode value peer recipient) := by
  have ok := payment.checked mode
  simp only [ServicePeerPayment.check,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine h.eval img cpu mem fit slot (by cases mode <;> simp [Mode.stack,Mode.words])
    ok.1.1.2.1 j _ ?_
  rintro b ⟨a,ran,_,_,rfl⟩
  refine payment.complete completion mode ?_ rfl rfl ?_ j
  exact (Transfer.image_eq ran ((site left right mode).collected ::
    mode.stack value peer recipient [])).trans img
  exact rw

end FormalEVM.IR.Auto

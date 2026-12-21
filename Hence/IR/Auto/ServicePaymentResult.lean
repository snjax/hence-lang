import Hence.IR.Auto.Success
import Hence.IR.Auto.ServiceCollector
import Hence.Market.Request

/-! Inversion rules for successful payment continuations. Each witness uses
    the actual child execution, including gas and its entire observation tree.
    No model of the token or ether recipient is assumed. -/
namespace Hence.IR.Auto
open World World.Execution
set_option maxRecDepth 12000
set_option maxHeartbeats 500000

variable {p : Process} {j : State} {o : Outcome} {token to : Address} {r : Transfer.Request}
  {ret gas eth : Nat} {tail : List Nat} {k : Process → Option Outcome}

theorem ServicePayout.invokeThen_success
    (eq : invokeThen j p gas token r ret tail k = some o) (ok : o.exit.success = true) :
    ∃ q, ServiceCharge.Returned (ready p gas token r (ret::tail)) token r ret tail q ∧
      k q = some o := by
  unfold invokeThen at eq
  dsimp only at eq
  prune_failures eq with ok
  obtain ⟨a,ran,eq⟩ := Option.bind_eq_some_iff.mp eq
  prune_failures eq with ok
  rename_i ack paid
  exact ⟨_,⟨a,ran,of_decide_eq_true ack,Nat.le_of_not_lt paid,rfl⟩,eq⟩

theorem ServicePayEth.sendThen_success
    (eq : sendThen j p to eth tail k = some o) (ok : o.exit.success = true) :
    ∃ a, run (Send.entry p to eth) (Send.child p to eth) = some a ∧ a.exit.success = true ∧
      let u := Send.finish p to eth tail a
      16 ≤ u.env.gas ∧ k (Send.proceed u tail) = some o := by
  unfold sendThen at eq
  split at eq
  · cases eq; contradiction
  split at eq
  · simp only [Send.settle,Bool.false_eq_true,↓reduceIte] at eq
    split at eq <;> cases eq <;> contradiction
  obtain ⟨a,ran,eq⟩ := Option.bind_eq_some_iff.mp eq
  dsimp only at eq
  split at eq
  next paid =>
    split at eq
    · cases eq; contradiction
    next gas => exact ⟨a,ran,paid,Nat.le_of_not_lt gas,eq⟩
  · simp only [Send.settle,Bool.false_eq_true,↓reduceIte] at eq
    split at eq <;> cases eq <;> contradiction

namespace ServicePaymentResult
open DSL.Service (Answer Effect)

abbrev Logs := List EVM.Storage.Log

def decode (req : DSL.Service.Invocation) (ex : Exit) : Answer :=
  match req with
  | .abi _ _ sig .. => .abi (Wire.decode sig.output ex).reply
  | .send .. => Exchange.Payment.reply ex

/-- The transfer helper insists on ABI true. Other non-empty requests
    in this service require a word. A plain value transfer needs only the
    CALL success bit. The successful receipt proves this classification
    against the actual calldata, so adding a colliding method requires
    discharging the same obligation. -/
def transferTag (data : Bytes) : Bool :=
  let id := data.take 4
  id == EVM.write 4 (Transfer.Request.transfer 0 0).id ||
  id == EVM.write 4 (Transfer.Request.transferFrom 0 0 0).id

def accepted (data : Bytes) (ex : Exit) : Bool :=
  if data.isEmpty then ex.success
  else if transferTag data then decide (Wire.decode .bool ex = .value 1)
  else (PeerCall.result ex).isSome

theorem tag (id : Nat) (payload : Bytes) :
    transferTag (EVM.write 4 id ++ payload) =
      (EVM.write 4 id == EVM.write 4 (Transfer.Request.transfer 0 0).id ||
       EVM.write 4 id == EVM.write 4 (Transfer.Request.transferFrom 0 0 0).id) := by
  unfold transferTag
  rw [List.take_left' (EVM.write_length 4 id)]

theorem transferAccepted {ex : Exit} (ack : Wire.decode .bool ex = .value 1) :
    accepted r.bytes ex = true := by
  have tag : transferTag r.bytes = true := by
    rw [Transfer.Request.bytes, tag]
    cases r <;> simp [Transfer.Request.id]
  have nonempty : r.bytes.isEmpty = false := by cases r <;> rfl
  simp only [accepted,nonempty,tag,Bool.false_eq_true,↓reduceIte,ack,decide_true]

/-- Each answer is backed by a launched CALL. The logs at the continuation
    are exactly those committed by the last child, including arbitrary token
    events. The parent's appended logs are handled separately. -/
inductive Payments (pool : Address) (baseObs : List Observation) :
    List Answer → List Effect → List Observation → Logs → Prop where
  | nil (logs : Logs) : Payments pool baseObs [] [] baseObs logs
  | paid {p : Process} {f : Frame} {j : State} {a : Outcome} {req : DSL.Service.Invocation}
      {rs tr ans}
      (before : Payments pool baseObs rs tr p.observations p.journal.ledger.state.logs)
      (self : p.env.owner = pool) (rw : p.env.readOnly = false)
      (bound : Market.Request.Binds p req f)
      (ran : run j f = some a) (covered : Gate.Covered pool j f a)
      (ok : a.exit.success = true) (reply : decode req a.exit = ans)
      (ack : accepted f.data a.exit = true) :
      Payments pool baseObs (rs ++ [ans]) (tr ++ [.call req ans])
        (p.observations ++ (⟨.call req.amount,f,a.exit,a.gasLeft⟩ :: a.observed))
        a.pending.ledger.state.logs

theorem Payments.blocked {pool baseObs rs tr obs logs}
    (h : Payments pool baseObs rs tr obs logs) :
    ∃ extra, obs = baseObs ++ extra ∧ ∀ o ∈ extra, Gate.Blocked pool o := by
  induction h with
  | nil => exact ⟨[],(List.append_nil _).symm,by simp⟩
  | paid _ _ _ _ _ covered _ _ _ ih =>
    obtain ⟨left,eq,safe⟩ := ih
    rw [eq,List.append_assoc]
    exact ⟨_,rfl,fun o mem => (List.mem_append.mp mem).elim (safe o)
      (covered.observations _ o)⟩

variable {code : Bytes} {reject perform : Nat} {baseObs : List Observation}
  {rs : List Answer} {tr : List Effect} {q : Process} {a : Outcome}

structure Open (code : Bytes) (p : Process) : Prop where
  img : image p = code
  direct : p.env.codeAt = p.env.owner
  busy : Gate.locked p.journal p.env.owner
  rw : p.env.readOnly = false

theorem Open.next (h : Open code p) (n : Nat) (cpu : EVM.Frame) :
    Open code (World.Execution.next p n cpu p.journal) :=
  ⟨h.img,h.direct,h.busy,h.rw⟩

/-- The helper SLOAD only warms a slot. Gate coverage preserves all client
    slots across the call, even for a token with arbitrary nested callbacks. -/
theorem transferred (shared : ServicePayout.Shared code reject perform gas)
    (h : Open code p) (fit : r.amount < 2^256)
    (prior : Payments p.env.owner baseObs rs tr p.observations p.journal.ledger.state.logs)
    (step : ServiceCharge.Returned (ServicePayout.ready p gas token r (ret::tail)) token r
      ret tail q) :
    let ans : Answer := .abi (.returned 1)
    Payments p.env.owner baseObs (rs ++ [ans]) (tr ++ [.call (Market.Request.write token r) ans])
      q.observations q.journal.ledger.state.logs ∧
    (project q.journal q.env.owner).current = (project p.journal p.env.owner).current ∧
    q.env.owner = p.env.owner ∧ q.env.sender = p.env.sender ∧ q.env.value = p.env.value ∧
    q.env.data = p.env.data := by
  let u := ServicePayout.ready p gas token r (ret::tail)
  obtain ⟨out,ran,ack,_,rfl⟩ := step
  have ok : out.exit.success = true := by cases e : out.exit <;> rw [e] at ack <;> first | rfl | contradiction
  obtain ⟨covered,safe⟩ := shared.transferLocked (p:=u) h.img h.direct h.busy ran (ret::tail)
  refine ⟨?_,safe.intact.persistent.trans ?_,rfl,rfl,rfl,rfl⟩
  · change Payments _ _ _ _ _ (Transfer.finish u token r (ret::tail) out).journal.ledger.state.logs
    rw [Transfer.committed ok]
    have reply : decode (Market.Request.write token r) out.exit = .abi (.returned 1) := by
      change DSL.Service.Answer.abi (Wire.decode r.signature.output out.exit).reply = _
      rw [show r.signature.output = .bool by cases r <;> rfl,ack]
      rfl
    exact .paid (p:=u) prior rfl h.rw (Market.Request.transfer u token fit) ran covered ok reply
      (transferAccepted (r:=r) ack)
  · change (project (patch p.journal p.env.owner ((project p.journal p.env.owner).touch 0))
      p.env.owner).current = _
    rw [project_patch]; rfl

theorem sent (shared : ServicePayout.Shared code reject perform gas)
    (h : Open code p)
    (prior : Payments p.env.owner baseObs rs tr p.observations p.journal.ledger.state.logs)
    (ran : run (Send.entry p to eth) (Send.child p to eth) = some a)
    (ok : a.exit.success = true) (rest : List Nat) :
    let q := Send.proceed (Send.finish p to eth rest a) rest
    let ans : Answer := .send true (Calls.data a.exit)
    Open code q ∧
    (project q.journal q.env.owner).current = (project p.journal p.env.owner).current ∧
    Payments p.env.owner baseObs (rs ++ [ans])
      (tr ++ [.call (Exchange.Payment.request to eth) ans]) q.observations q.journal.ledger.state.logs := by
  obtain ⟨held,safe⟩ := shared.sendLocked h.img h.direct h.busy to eth
  have covered := safe a ran
  refine ⟨⟨(Send.image_eq ran rest).trans h.img,h.direct,?_,h.rw⟩,
    congrFun (Send.storage ran rest) p.env.owner,?_⟩
  · change Gate.locked (Send.finish p to eth rest a).journal p.env.owner
    rw [Send.commit ok]
    change a.pending.ledger.state.transient p.env.owner 0 ≠ 0
    rw [covered.root.after.transient]
    exact held
  · change Payments _ _ _ _ _ (Send.finish p to eth rest a).journal.ledger.state.logs
    rw [Send.commit ok]
    refine .paid (p:=p) prior rfl h.rw (Market.Request.payment p to eth).1 ran covered ok ?_ ok
    change DSL.Service.Answer.send a.exit.success _ = _
    rw [ok]

end ServicePaymentResult
end Hence.IR.Auto

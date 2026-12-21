import Hence.IR.Auto.CallWord
import Hence.IR.Auto.ServicePaymentResult

/-! Replay a paid ABI call with a checked word result. The returned word and
    the payment are derived from the actual child frame and exit. No behaviour
    of the recipient is assumed. -/
namespace Hence.IR.Auto
open World World.Execution
open DSL.Service (Answer Effect)
set_option maxRecDepth 12000
set_option maxHeartbeats 500000

variable {j : State} {p : Process} {target : Address} {value : Nat} {args : Bytes}
  {xs : List Nat} {k : StaticWord.Continuation} {o : Outcome}

/-- Success of the outer frame excludes a declined call, short return,
    failed peer or unpaid continuation. -/
theorem CallWord.invoke_success (eq : invoke j p target value args xs k = some o)
    (ok : o.exit.success = true) :
    ∃ a n, run (PeerCall.entry p target value) (PeerCall.child p target value args) = some a ∧
      PeerCall.result a.exit = some n ∧
      let b := PeerCall.finish p target value args xs a
      27 ≤ b.env.gas ∧ k (PeerCall.proceed b xs) n = some o := by
  unfold invoke at eq
  split at eq
  · exact (impossibleExit eq ok rfl).elim
  split at eq
  · simp only [StaticWord.settle,show PeerCall.result .refused = none from rfl] at eq
    prune_failures eq with ok
  obtain ⟨a,ran,eq⟩ := Option.bind_eq_some_iff.mp eq
  unfold StaticWord.settle at eq
  prune_failures eq with ok
  rename_i n word paid
  exact ⟨a,n,ran,word,Nat.le_of_not_lt paid,eq⟩

namespace ServiceCallWordResult
open ServicePaymentResult (Open Payments decode transferTag accepted)

def ReturnsWord : DSL.Service.Invocation → Prop
  | .abi _ _ sig .. => sig.output = .uint
  | .send .. => False

theorem peerWord (mode : Market.Peer.Mode) (p : Process) (value : Nat) (target recipient : Address) :
    ReturnsWord (mode.request p value target recipient) := by cases mode <;> rfl

private theorem messageAmount {req : DSL.Service.Invocation} {i : EVM.Input}
    (msg : ServiceRoute.message req = some i) : req.amount = i.value := by
  cases req with
  | send => obtain rfl := Option.some.inj msg; rfl
  | abi _ _ sig words =>
    cases enc : Wire.arguments sig.inputs words <;> simp [ServiceRoute.message,enc] at msg
    subst i
    rfl

private theorem decoded {req : DSL.Service.Invocation} {ex : Exit} {n : Nat}
    (word : ReturnsWord req) (read : PeerCall.result ex = some n) :
    decode req ex = .abi (.returned n) := by
  cases req with
  | send => contradiction
  | abi _ _ sig =>
    change sig.output = .uint at word
    simp only [decode,word,PeerCall.reply.mp read]

variable {code : Bytes} {reject : Nat} {baseObs : List Observation}
  {rs : List Answer} {tr : List Effect}

/-- Append the bound request to an arbitrary prior payment history. The
    resumed frame retains the caller's storage and gate, with the child's
    committed logs and actual observation subtree. -/
theorem invoke_paid (eq : CallWord.invoke j p target value args xs k = some o)
    (ok : o.exit.success = true) (gate : Gate.Installed code reject) (h : Open code p)
    (req : DSL.Service.Invocation) (bound : Market.Request.Binds p req (PeerCall.child p target value args))
    (word : ReturnsWord req) (payload : transferTag args = false)
    (prior : Payments p.env.owner baseObs rs tr p.observations p.journal.ledger.state.logs) :
    ∃ q x, let ans : Answer := .abi (.returned x)
      k q x = some o ∧ Open code q ∧
      Payments p.env.owner baseObs (rs ++ [ans]) (tr ++ [.call req ans])
        q.observations q.journal.ledger.state.logs ∧
      (project q.journal q.env.owner).current = (project p.journal p.env.owner).current ∧
      q.env.owner = p.env.owner ∧ q.env.sender = p.env.sender ∧ q.env.value = p.env.value ∧
      q.env.data = p.env.data ∧ x < 2^256 := by
  obtain ⟨a,x,ran,read,_,finish⟩ := CallWord.invoke_success eq ok
  have paid : a.exit.success = true := by
    rw [PeerCall.result_eq] at read
    split at read
    next full => exact full.1
    contradiction
  have installed : Gate.Installed (p.journal.ledger.code p.env.owner) reject := by
    rw [← h.direct]; change Gate.Installed (image p) reject; rw [h.img]; exact gate
  have covered := (CallWord.blocked installed h.busy ran).1
  have same : (PeerCall.entry p target value).ledger.state = p.journal.ledger.state := by
    simp only [PeerCall.entry,Send.entry,Calls.Ledger.transfer]
    split <;> rfl
  let u := PeerCall.finish p target value args xs a
  refine ⟨PeerCall.proceed u xs,x,finish,⟨(PeerCall.image_eq ran xs).trans h.img,h.direct,?_,h.rw⟩,
    ?_,?_,rfl,rfl,rfl,rfl,of_decide_eq_true (Wire.reply_fits (PeerCall.reply.mp read))⟩
  · change Gate.locked u.journal p.env.owner
    rw [Gate.locked,PeerCall.committed paid,covered.root.after.transient,same]
    exact h.busy
  · have ack : accepted args a.exit = true := by
      simp [accepted,payload,read,paid]
    have payment := Payments.paid (p:=p) prior rfl h.rw bound ran covered paid (decoded word read) ack
    have amount : req.amount = value := messageAmount bound.1
    rw [amount] at payment
    change Payments _ _ _ _ u.observations u.journal.ledger.state.logs
    rw [PeerCall.committed paid]
    exact payment
  · change u.journal.ledger.state.current p.env.owner = _
    rw [PeerCall.committed paid,covered.root.after.persistent,same]
    rfl

end ServiceCallWordResult
end Hence.IR.Auto

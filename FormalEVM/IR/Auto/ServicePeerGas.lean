import FormalEVM.IR.Auto.ServiceSwapGas
import FormalEVM.IR.Auto.ServiceRouteSettlement

/-! Backward funding for a routed payment. The word-returning peer may be
    cold or absent, may receive zero value, and may coincide with the token.
    A missing budget uses the EIP-150 residual and disables the spend claim.
    Unsupported child runs remain unsupported. -/
namespace FormalEVM.IR.Auto.ServicePeerGas
open EVM World.Execution ServiceSwapGas
open World hiding Bytes
open Market.Peer (Mode)
open FrameProof.Remote
open ServiceQuotes (ChildBudget)
set_option maxRecDepth 16000
set_option maxHeartbeats 600000

/-- Keep the transfer limit even with an unpriced peer. No STATICCALL is
    made by the collector or its payment tail. Clearing the query limit
    then prevents a spend claim for the whole suffix. -/
def policy (c : Limits) (b : ChildBudget) : Limits :=
  if b.isSome then c else {c with query := none}

theorem policy_bounded (c : Limits) (b : ChildBudget) :
    (policy c b).bounded ↔ c.bounded ∧ b.isSome := by
  cases b <;> simp [policy, Limits.bounded]

/-- An independent condition on actual CALLs, including nested ones. If
    token and peer coincide, a zero-value CALL must obey both limits. -/
def Metered (b : ChildBudget) (peer : Address) (result : Option Outcome) : Prop :=
  ∀ o, result = some o → ∀ x ∈ o.observed, x.frame.owner = peer →
    ∀ n, x.kind = .call n → Covers b x

theorem unmetered (peer : Address) (result : Option Outcome) :
    Metered none peer result := by simp [Metered, ServiceSwapGas.Covers]

variable {c : Limits} {b : ChildBudget} {j : State} {p q : Process} {t peer recipient : Address}
  {cap tail fee value : Nat} {result : Option Outcome} {xs : List Nat}

/-- Cold GAS + CALL including value transfer and new-account surcharge.
    We count no stipend toward the required grant, so zero value is safe. -/
def launch (b : ChildBudget) (tail : Nat) :=
  match b with
  | none => 36602 + 64 * tail
  | some (need, spend) => Reserve.call 36602 need spend 0 tail

theorem launch_min (b : ChildBudget) (tail : Nat) :
    36602 + tail ≤ launch b tail := by
  cases b <;> simp only [launch, Reserve.call] <;> omega

private theorem cold (p : Process) (peer : Address) (value : Nat) :
    PeerCall.fee p peer value ≤ 36602 := by
  unfold PeerCall.fee Send.fee
  repeat' split
  all_goals decide

private theorem afterLaunch {x : Observation}
    (grant : x.frame.gas = PeerCall.grant p peer value)
    (left : q.env.gas = p.env.gas - PeerCall.fee p peer value -
      PeerCall.reserve p peer value + x.gasLeft)
    (known : c.bounded → b.isSome) (meter : Covers b x)
    (paid : launch b tail ≤ p.env.gas) :
    tail ≤ q.env.gas ∧ (c.bounded → p.env.gas + tail ≤ q.env.gas + launch b tail) := by
  have cost := cold p peer value
  have pos : 2 ≤ PeerCall.fee p peer value := Nat.le_add_right _ _
  have forwarded : PeerCall.reserve p peer value = p.env.gas - PeerCall.fee p peer value -
      (p.env.gas - PeerCall.fee p peer value) / 64 := by
    unfold PeerCall.reserve Calls.forwarded
    exact Nat.min_eq_right (by omega)
  cases b with
  | none =>
    refine ⟨?_, fun h => by have := known h; contradiction⟩
    simp only [launch] at paid
    omega
  | some pair =>
    obtain ⟨need, spend⟩ := pair
    simp only [launch, Reserve.call] at paid ⊢
    have room : Reserve.inverse need ≤ p.env.gas - PeerCall.fee p peer value := by omega
    have enough := Reserve.inverse_iff.mp room
    unfold PeerCall.grant at grant
    have used : x.frame.gas - x.gasLeft ≤ spend := meter rfl (show need ≤ x.frame.gas by omega)
    exact ⟨by omega, fun _ => by omega⟩

def guard (tail : Nat) := max 32 (27 + tail)

private theorem settle {cont : StaticWord.Continuation} {ex : Exit}
    (next : ∀ q x, Funded c t q tail (cont q x)) :
    Funded c t p (guard tail) (StaticWord.settle j p xs ex cont) := by
  unfold StaticWord.settle
  cases PeerCall.result ex with
  | none => exact denied (fee:=32) (Nat.le_max_left _ _)
  | some x =>
    exact (timed (j:=j) (p:=p) (fee:=27) (next (PeerCall.proceed p xs) x)
      rfl rfl rfl).weaken (Nat.le_max_right _ _)

/-- Independent of the call payload and of how the returned word is used.
    The refusal and malformed reply edges do not enter the continuation. -/
theorem call {args : Bytes} {cont : StaticWord.Continuation}
    (known : c.bounded → b.isSome)
    (next : ∀ q x, Funded c t q tail (cont q x))
    (meter : Metered b peer (CallWord.invoke j p peer value args xs cont)) :
    Funded c t p (launch b (guard tail)) (CallWord.invoke j p peer value args xs cont) := by
  have cost := cold p peer value
  have min := launch_min b (guard tail)
  revert meter
  unfold CallWord.invoke
  split
  next invalid =>
    intro _
    rcases invalid with low | static
    · exact stopped (.inr (by omega))
    · exact stopped (.inl static.1)
  split
  · intro _
    have gas : (PeerCall.declined p peer value xs).env.gas =
        p.env.gas - PeerCall.fee p peer value + Send.grant value := rfl
    exact (settle next).localStep (fee:=36602) rfl rfl (by omega) min
  cases ran : run (PeerCall.entry p peer value) (PeerCall.child p peer value args) with
  | none => intro _ o h; contradiction
  | some a =>
    intro meter
    simp only [Option.bind_some] at meter ⊢
    let q := PeerCall.finish p peer value args xs a
    let x : Observation := ⟨.call value,PeerCall.child p peer value args,a.exit,a.gasLeft⟩
    have seen : q.observations = p.observations ++ (x :: a.observed) := rfl
    intro o done
    obtain ⟨ys, obs, post⟩ := settle (j:=j) (p:=q) (xs:=xs) (ex:=a.exit) next o done
    refine ⟨(x :: a.observed) ++ ys, by rw [obs, seen, List.append_assoc], fun track rw paid => ?_⟩
    have cover := meter o done x (by rw [obs, seen]; simp) rfl value rfl
    have sub : c.tracks t ys := fun y mem => track y (List.mem_append_right _ mem)
    obtain ⟨enough, used⟩ := afterLaunch (p:=p) (q:=q) (peer:=peer) (value:=value)
      rfl rfl known cover paid
    obtain ⟨exit, spent⟩ := post sub rw enough
    exact ⟨exit, fun h => by have := used h; have := spent h; omega⟩

/-- Lift a continuation-local assumption on the actual returned trace.
    A failing prefix may bypass the continuation altogether. -/
theorem underTimed {P : Option Outcome → Prop} (h : P result → Funded c t q tail result)
    (seen : q.observations = p.observations)
    (write : q.env.readOnly = p.env.readOnly)
    (cost : q.env.gas = p.env.gas - fee) :
    P (Market.Exact.low j p fee result) →
    Funded c t p (fee+tail) (Market.Exact.low j p fee result) := by
  unfold Market.Exact.low
  split
  · exact fun _ => stopped (.inr (by omega))
  exact fun ok => (h ok).localStep (fee:=fee) seen write (by omega) (Nat.le_refl _)

/-- Reuse the strict transfer rule even when continuation costs depend
    on actual peer observations. Only an entered continuation is filtered. -/
theorem underTransfer {P : Option Outcome → Prop} {gas ret : Nat}
    {r : Transfer.Request} {k : Process → Option Outcome}
    (next : ∀ q, P (k q) → Funded c t q tail (k q)) :
    let result := ServicePayout.invokeThen j p gas t r ret xs k
    P result → Funded c t p (performBudget c tail) result := by
  classical
  let filtered (q : Process) := if P (k q) then k q else none
  have fund : ∀ q, Funded c t q tail (filtered q) := by
    intro q
    unfold filtered
    split
    · exact next q (by assumption)
    · intro o h; contradiction
  have eq : P (ServicePayout.invokeThen j p gas t r ret xs k) →
      ServicePayout.invokeThen j p gas t r ret xs k =
        ServicePayout.invokeThen j p gas t r ret xs filtered := by
    unfold ServicePayout.invokeThen
    dsimp only
    split
    · exact fun _ => rfl
    split
    · exact fun _ => rfl
    split
    · exact fun _ => rfl
    cases run (Transfer.entry (ServicePayout.ready p gas t r (ret::xs)) t)
        (Transfer.child (ServicePayout.ready p gas t r (ret::xs)) t r) with
    | none => exact fun _ => rfl
    | some a =>
      simp only [Option.bind_some]
      split
      · split
        · exact fun _ => rfl
        · exact fun ok => (ite_eq_left ok).symm
      · exact fun _ => rfl
  dsimp only
  intro covers
  rw [eq covers]
  exact paidTransfer fund

private theorem assembly (mode : Mode) (i : Input) (m : Bytes) :
    mode.cost i m ≤ 76 := by
  simp only [Mode.cost, Market.Peer.headFee, Market.Peer.storeFee, Market.Peer.header,
    Mode.two, Mode.one, List.length_append, write_length, Market.Peer.first_length,
    EVM.expand, show (32 = 0) = False by decide, ↓reduceIte,
    memCost, words, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMul, Nat.reducePow]
  omega

variable {raw : List Nat} {deps : DSL.Service.Imports} {code : Bytes}
  {perform gas paid sold ret : Nat} {s : ServicePeerPayment.Site} {mode : Mode}

/-- Allow the larger of the two return shuffles. Event price comes from
    the actual checked event layout. -/
def paymentBudget (b : ChildBudget) (tail : Nat) := 76 + launch b (guard (25 + tail))

theorem payment (known : c.bounded → b.isSome) :
    let result := ServicePeerCompletion.outcome j p s code paid
      (ServiceCompletion.event raw deps "EthPurchase") mode value peer recipient
    Metered b peer result → Funded c t p (paymentBudget b (ethTail raw deps code paid)) result := by
  dsimp only
  let q := ServicePeerPayment.ready p s mode value peer recipient
  let k := ServicePeerCompletion.receipt j code paid
    (ServiceCompletion.event raw deps "EthPurchase") mode value
  have receipt : ∀ q x, Funded c t q (25 + ethTail raw deps code paid) (k q x) := by
    intro q x
    have le : ServicePeerPayment.charge mode ≤ 25 := by cases mode <;> simp [ServicePeerPayment.charge]
    unfold k ServicePeerCompletion.receipt ethTail
    apply returned
    exact Nat.add_le_add_right le _
  have price := assembly mode (Pure.input p.env) p.cpu.memory
  have called := call (j:=j) (p:=q) (args:=mode.data (Pure.input p.env) recipient)
    (peer:=peer) (value:=value) (xs:=mode.stack value peer recipient []) (cont:=k)
    known receipt
  have bound := underTimed (j:=j) (p:=p) (q:=q) (P:=Metered b peer)
    (fee:=mode.cost (Pure.input p.env) p.cpu.memory) called rfl rfl rfl
  intro meter
  exact (bound meter).weaken (Nat.add_le_add_right price _)

/-- Budget from the collector through payment, logging, release and ABI return. -/
def budget (c : Limits) (b : ChildBudget) (tail : Nat) :=
  51 + performBudget c (paymentBudget b tail)

/-- A funded collector may use either route, regardless of operand values,
    stack prefix or which ABI guard fails. -/
theorem collected (known : c.bounded → b.isSome) :
    let result := ServiceCharge.outcome j p perform gas ret sold t xs (fun q =>
      ServicePeerCompletion.outcome j q s code paid (ServiceCompletion.event raw deps "EthPurchase")
        mode value peer recipient)
    Metered b peer result → Funded c t p (budget c b (ethTail raw deps code paid)) result := by
  dsimp only
  have called := underTransfer (P:=Metered b peer) (j:=j)
    (p:=ServiceCharge.packed p perform ret sold xs) (gas:=gas) (ret:=ret)
    (xs:=xs) (r:=ServiceCharge.request p sold) (fun q =>
      payment (p:=q) (j:=j) (s:=s) (t:=t) (mode:=mode) (value:=value) (recipient:=recipient)
        (raw:=raw) (deps:=deps) (code:=code) (paid:=paid) known)
  exact underTimed (p:=p) (j:=j) (P:=Metered b peer) (fee:=51) called rfl rfl rfl

theorem budget_policy (c : Limits) (b : ChildBudget) (tail : Nat) :
    budget (policy c b) b tail = budget c b tail := by cases b <;> rfl

/-- Connect an arbitrary metered condition path to its funded tail. -/
theorem checked {P : Option Outcome → Prop} {ok : Bool} {dst : EVM.Frame}
    {k : Process → Option Outcome} (reject : 5 ≤ tail)
    (fund : ∀ q, P (k q) → Funded c t q tail (k q)) :
    let result := ServiceReplay.CheckedPath.resume j p ok dst fee k
    P result → Funded c t p (fee + tail) result := by
  unfold ServiceReplay.CheckedPath.resume
  dsimp only
  split
  · exact underTimed (j:=j) (p:=p) (fee:=fee) (P:=P)
      (fund (next p fee dst p.journal)) rfl rfl rfl
  · exact fun _ => denied (Nat.add_le_add_left reject fee)

variable {sites : ServiceRoutes.Settlements} {r : ServiceRoutes.Hop}
  {collect peerInput peerOutput price quote : Nat}

/-- Both exact modes and all lists of price limits, including empty ones.
    The fee comes from the priced path, including a rejected price. -/
theorem settled (known : c.bounded → b.isSome) :
    let result := ServiceRouteSettlement.outcome raw deps code sites collect perform gas paid
      peerInput peerOutput j p r price quote t peer recipient fee
    Metered b peer result →
      Funded c t p (fee + budget c b (ethTail raw deps code paid)) result := by
  unfold ServiceRouteSettlement.outcome
  dsimp only
  refine checked (P:=Metered b peer) ?_ ?_
  · unfold budget; omega
  · intro q
    exact collected (raw:=raw) (deps:=deps) (code:=code) (paid:=paid) (j:=j) (p:=q)
      (t:=t) (peer:=peer) (recipient:=recipient) known

/-- Select the ordinary limits for metered peers and the threshold-only
    policy otherwise. Apply after rewriting by ServiceRouteSettlement.Settles. -/
theorem funded (c : Limits) (b : ChildBudget) :
    let result := ServiceRouteSettlement.outcome raw deps code sites collect perform gas paid
      peerInput peerOutput j p r price quote t peer recipient fee
    Metered b peer result →
      Funded (policy c b) t p (fee + budget c b (ethTail raw deps code paid)) result := by
  rw [← budget_policy c b]
  exact settled (fun h => ((policy_bounded c b).mp h).2)

end FormalEVM.IR.Auto.ServicePeerGas

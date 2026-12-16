import FormalEVM.IR.Auto.ServiceGatedObservations
import FormalEVM.IR.Auto.ServiceRouteResolution
import FormalEVM.IR.Auto.ServiceRoutePrice
import FormalEVM.IR.Auto.ServiceRouteSettlement

/-! Extend the metered observation checker to registry lookups, peer quotes
    and payments. A static child must run under the same gate as any other
    child. Static execution is used separately to preserve the parent ledger. -/
namespace FormalEVM.IR.Auto.Observations
open World World.Execution Market ServicePaymentResult ServiceRoutes
set_option maxRecDepth 18000
set_option maxHeartbeats 500000

variable {code args : EVM.Bytes} {j : State} {p : Process} {a o : Outcome}
  {token to peer factory asset : Address} {xs : List Nat}
  {k : StaticWord.Continuation} {perform reject gas ret n x : Nat}
  {result : Option Outcome}

theorem low (cont : Guarded code p result) :
    Guarded code p (Exact.low j p n result) := by
  intro h pre o eq
  unfold Exact.low at eq
  split at eq
  · cases eq; exact pre
  · exact cont h pre eq

/-- Both word-call variants use the same metered return check. -/
theorem wordReply {pool : Address} {ex : Exit} (pre : Safe pool p.observations)
    (cont : ∀ x, PeerCall.result ex = some x →
      k (PeerCall.proceed p xs) x = some o → Safe pool o.observed)
    (eq : StaticWord.settle j p xs ex k = some o) : Safe pool o.observed := by
  unfold StaticWord.settle at eq
  split at eq
  · split at eq <;> cases eq <;> exact pre
  next v ok =>
    split at eq
    · cases eq; exact pre
    · exact cont v ok eq

variable (shared : ServicePayout.Shared code reject perform gas)
include shared

theorem installed (h : Open code p) : Gate.Installed (p.journal.ledger.code p.env.owner) reject := by
  rw [← h.direct]; change Gate.Installed (image p) reject; rw [h.img]; exact shared.gate

theorem staticChild
    (ran : run (StaticRead.entry p token) (StaticRead.child p token args) = some a)
    (h : Open code p) (pre : Safe p.env.owner p.observations) (xs : List Nat) :
    let q := StaticRead.finish p token args xs a
    Open code q ∧ Safe q.env.owner q.observations := by
  refine ⟨⟨(StaticRead.image_eq ran xs).trans h.img,h.direct,?_,h.rw⟩,
    pre.extend (StaticWord.blocked (installed shared h) h.busy ran).1 .staticCall⟩
  rw [Gate.locked,StaticRead.ledger ran]
  exact h.busy

theorem staticWord (cont : ∀ q v, Guarded code q (k q v)) :
    Guarded code p (StaticWord.invoke j p token args xs k) := by
  intro h pre o eq
  unfold StaticWord.invoke at eq
  split at eq
  · cases eq; exact pre
  split at eq
  · exact wordReply (p := StaticRead.declined p token xs) (ex := .refused) pre (fun _ ok => by cases ok) eq
  obtain ⟨a,ran,eq⟩ := Option.bind_eq_some_iff.mp eq
  obtain ⟨keep,added⟩ := staticChild shared ran h pre xs
  exact wordReply added (fun v _ => cont _ v (keep.next _ _) added) eq

/-- A non-static peer may change the ledger. Only a terminal continuation
    that creates no more external observations is accepted by this rule. -/
theorem callWord (last : ∀ q v o, k q v = some o → o.observed = q.observations) :
    Guarded code p (CallWord.invoke j p token n args xs k) := by
  intro h pre o eq
  unfold CallWord.invoke at eq
  split at eq
  · cases eq; exact pre
  split at eq
  · exact wordReply (p := PeerCall.declined p token n xs) (ex := .refused) pre (fun _ ok => by cases ok) eq
  obtain ⟨a,ran,eq⟩ := Option.bind_eq_some_iff.mp eq
  have added := pre.extend (CallWord.blocked (installed shared h) h.busy ran).1 (.call n)
  refine wordReply added ?_ eq
  intro v _ done
  rw [last _ _ _ done]
  exact added

variable {registry find : Nat} {r : Hop} {path : EntryPath r code reject find}
  {step : ServiceRoutes.Continue}

theorem search (cont : ∀ q v, Guarded code q (k q v)) :
    Guarded code p (ServiceFind.search j p registry factory asset ret xs k) := by
  apply low
  intro h pre o eq
  split at eq
  · cases eq; exact pre
  split at eq
  · rw [rejected eq]; exact pre
  obtain ⟨a,ran,eq⟩ := Option.bind_eq_some_iff.mp eq
  have ready : Open code (Find.readyAt registry p asset ret xs) := by
    refine ⟨?_,h.direct,?_,h.rw⟩
    · rw [image,ServiceFind.readyLedger]; exact h.img
    · rw [Gate.locked,ServiceFind.readyLedger]; exact h.busy
  obtain ⟨keep,added⟩ := staticChild shared ran ready pre (ret::xs)
  dsimp only at eq
  split at eq
  · exact timed (cont _ _) keep added eq
  · rw [rejected eq]; exact added

omit shared in
theorem resume (cont : ∀ q peer to, Guarded code q (step q peer to)) :
    Guarded code p (path.guarded j step to p peer) := by
  unfold EntryPath.guarded
  dsimp only
  split
  · exact timed (cont _ _ _)
  · exact deny

theorem route (cont : ∀ q peer to, Guarded code q (step q peer to))
    (img : image p = code) (owner : p.env.codeAt = p.env.owner)
    (pre : Safe p.env.owner p.observations)
    (eq : path.outcome j p registry factory step = some o) :
    Safe p.env.owner o.observed := by
  unfold EntryPath.outcome at eq
  dsimp only at eq
  split at eq
  · cases eq; exact pre
  next notStatic =>
    generalize 105 + (if r.lookup then 17 else 11) = cost at eq
    unfold Exact.low at eq
    split at eq
    · cases eq; exact pre
    have h : Open code (r.arrival find p) :=
      ⟨img,owner,r.held find p,Bool.eq_false_iff.mpr notStatic⟩
    split at eq
    · exact search shared (fun _ _ => resume cont) h pre eq
    · exact resume cont h pre eq

variable {head pc fee reserveGas exit : Nat} {ends : Settlements}
  {e : DSL.Exchange.Exact} {settle : ServiceRoutePrice.Continue}

omit shared in
theorem routePrice (cont : ∀ q v, Guarded code q (k q v)) :
    Guarded code p (ServiceRoutePrice.priced j fee reject exit pc xs e n k p x) := by
  unfold ServiceRoutePrice.priced
  dsimp only
  cases DSL.Exchange.price e x (snapshot p).balance n with
  | failure => exact deny
  | success v => exact timed (cont _ v)

theorem routeReserve (cont : ∀ q v, Guarded code q (k q v)) :
    Guarded code p (ServiceRoutePrice.reserve j p token head ret xs k) := by
  apply low
  exact query shared (fun q => cont q _)

theorem input (cont : ∀ q v n, Guarded code q (settle q v n)) :
    Guarded code p (ServiceRoutePrice.input j p pc reject exit ends token peer to settle) := by
  unfold ServiceRoutePrice.input
  dsimp only
  exact timed (routeReserve shared (fun _ _ => routePrice (fun _ _ => cont _ _ _)))

theorem fromPeer (cont : ∀ q v n, Guarded code q (settle q v n)) :
    Guarded code p (ServiceRoutePrice.fromPeer j pc reject exit ends token peer to settle p n) := by
  unfold ServiceRoutePrice.fromPeer
  dsimp only
  apply timed
  apply routeReserve shared
  intro q v
  split
  · exact deny
  · exact routePrice (fun _ _ => cont _ _ _)

theorem output (cont : ∀ q v n, Guarded code q (settle q v n)) :
    Guarded code p (ServiceRoutePrice.output j p pc reject exit reserveGas ends token peer to settle) := by
  unfold ServiceRoutePrice.output
  dsimp only
  exact timed (staticWord shared (fun _ _ => fromPeer shared cont))

variable {raw : List Nat} {deps : DSL.Service.Imports}
  {paid peerInput peerOutput collect : Nat} {s : ServicePeerPayment.Site}
  {ev : DSL.Event} {mode : Peer.Mode}

theorem paidPeer :
    Guarded code p (ServicePeerCompletion.outcome j p s code paid ev mode n peer to) := by
  unfold ServicePeerCompletion.outcome
  exact timed (callWord shared (fun _ _ _ eq => returned eq))

theorem routedSettlement :
    Guarded code p (ServiceRouteSettlement.outcome raw deps code ends collect perform gas paid
      peerInput peerOutput j p r x n token peer to fee) := by
  unfold ServiceRouteSettlement.outcome ServiceReplay.CheckedPath.resume
  dsimp only
  split
  · exact timed (timed (transfer shared fun _ => paidPeer shared))
  · exact deny

end FormalEVM.IR.Auto.Observations

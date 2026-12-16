import FormalEVM.IR.Auto.ServiceObservations
import FormalEVM.IR.Auto.ServicePaymentResult
import FormalEVM.IR.Auto.ServiceSettlement

/-! Callback policy for metered continuations. Each call extends the exact
    observation list with a guarded child tree. The continuation runs with
    the lock still held. A local stop, including exhaustion after a child
    returns, preserves the observed prefix. -/
namespace FormalEVM.IR.Auto.Observations
open World World.Execution Market ServicePaymentResult
set_option maxRecDepth 18000
set_option maxHeartbeats 500000

variable {code : EVM.Bytes} {j : State} {p q : Process} {o : Outcome}
  {token to : Address} {req : Transfer.Request} {xs : List Nat}
  {k : Process → Option Outcome} {perform reject gas ret n : Nat}
  {result : Option Outcome}

def Safe (pool : Address) (os : List Observation) := ∀ v ∈ os, Gate.Blocked pool v

theorem Safe.extend {os : List Observation} {pool : Address} {f : World.Frame}
    (pre : Safe pool os) (tree : Gate.Covered pool j f o) (kind : Kind) :
    Safe pool (os ++ (⟨kind,f,o.exit,o.gasLeft⟩ :: o.observed)) :=
  fun v mem => (List.mem_append.mp mem).elim (pre v) (tree.observations kind v)

/-- The same precondition is passed between independent checked call
    combinators. No assumption on the amount of gas or the outcome. -/
def Guarded (code : EVM.Bytes) (p : Process) (result : Option Outcome) :=
  Open code p → Safe p.env.owner p.observations →
    ∀ {o}, result = some o → Safe p.env.owner o.observed

theorem final {s : State} {e : Exit} : Guarded code p (Gate.finalResult j p n s e) := by
  intro _ pre o eq
  rwa [returned eq]

theorem deny : Guarded code p (Gate.rejected j p n) := by
  intro _ pre o eq
  rwa [rejected eq]

theorem timed {cpu : EVM.Frame}
    (cont : Guarded code (next p n cpu p.journal) result) :
    Guarded code p (Exact.low j p n result) := by
  intro h pre o eq
  unfold Exact.low at eq
  split at eq
  · cases eq; exact pre
  · exact cont (h.next _ _) pre eq

variable (shared : ServicePayout.Shared code reject perform gas)

include shared in
theorem send (cont : ∀ q, Guarded code q (k q)) :
    Guarded code p (ServicePayEth.sendThen j p to n xs k) := by
  intro h pre o eq
  unfold ServicePayEth.sendThen at eq
  split at eq
  · cases eq; exact pre
  split at eq
  · simp only [Send.settle, Bool.false_eq_true, ↓reduceIte] at eq
    split at eq <;> cases eq <;> exact pre
  obtain ⟨a,ran,eq⟩ := Option.bind_eq_some_iff.mp eq
  have tree := (shared.sendLocked h.img h.direct h.busy to n).2 a ran
  have added := pre.extend tree (.call n)
  dsimp only at eq
  split at eq
  next ok =>
    split at eq
    · cases eq; exact added
    · exact cont _ (sent shared h (.nil _) ran ok xs).1 added eq
  · simp only [Send.settle, Bool.false_eq_true, ↓reduceIte] at eq
    split at eq <;> cases eq <;> exact added

include shared in
theorem transfer (cont : ∀ q, Guarded code q (k q)) :
    Guarded code p (ServicePayout.invokeThen j p gas token req ret xs k) := by
  intro h pre o eq
  unfold ServicePayout.invokeThen at eq
  dsimp only at eq
  split at eq
  · cases eq; exact pre
  split at eq
  · cases eq; exact pre
  split at eq
  · rw [rejected eq]; exact pre
  obtain ⟨a,ran,eq⟩ := Option.bind_eq_some_iff.mp eq
  let u := ServicePayout.ready p gas token req (ret::xs)
  obtain ⟨tree,keep⟩ := shared.transferLocked (p:=u) h.img h.direct h.busy ran (ret::xs)
  have added := pre.extend tree (.call 0)
  split at eq
  · split at eq
    · cases eq; exact added
    · refine cont (Gate.back (Transfer.finish u token req (ret::xs) a) ret xs 49) ⟨?_,h.direct,keep.held h.busy,h.rw⟩ added eq
      change (Transfer.finish u token req (ret::xs) a).journal.ledger.code p.env.codeAt = code
      rw [show p.env.codeAt = u.env.owner from h.direct,keep.intact.code]
      change p.journal.ledger.code p.env.owner = code
      rw [←h.direct]
      exact h.img
  · rw [rejected eq]; exact added

include shared in
theorem query (cont : ∀ q, Guarded code q (k q)) :
    Guarded code p (Exact.query j p token n ret xs k) := by
  intro h pre o eq
  unfold Exact.query at eq
  dsimp only at eq
  split at eq
  · cases eq; exact pre
  split at eq
  · rw [rejected eq]; exact pre
  obtain ⟨a,ran,eq⟩ := Option.bind_eq_some_iff.mp eq
  have gate : Gate.Installed (p.journal.ledger.code p.env.owner) reject := by
    rw [← h.direct]; change Gate.Installed (image p) reject; rw [h.img]; exact shared.gate
  have tree := (Query.blocked gate h.busy ran).1
  have added := pre.extend tree .staticCall
  split at eq
  next ok =>
    obtain ⟨v,reply⟩ := Option.isSome_iff_exists.mp ok
    have keep := Query.preserved ran reply n ret xs
    unfold Exact.low at eq
    split at eq
    · cases eq; exact added
    · refine cont _ ⟨keep.image.trans h.img,?_,?_,keep.readOnly.trans h.rw⟩ added eq
      · rw [keep.frame]; exact h.direct
      · exact keep.locked.mpr h.busy
  · rw [rejected eq]; exact added

variable {raw : List Nat} {deps : DSL.Service.Imports}
  {head resume pc exit sendEth collect ethPaid tokenPaid limit : Nat} {site : ServiceReserve.Site}
  {out : ServicePriceLimits.Targets} {dir : DSL.Exchange.Direction} {e : DSL.Exchange.Exact}
  {cont : StaticWord.Continuation}

include shared

/-- The same lock acquisition and first read can dispatch to any certified
    continuation, independently of the saved arguments and price formula. -/
theorem reserve (next : ∀ q n, Guarded code q (cont q n))
    (img : image p = code) (owner : p.env.codeAt = p.env.owner)
    (pre : Safe p.env.owner p.observations)
    (eq : ServiceQuoteResult.readReserve j p token pc site head xs cont = some o) :
    Safe p.env.owner o.observed := by
  unfold ServiceQuoteResult.readReserve at eq
  dsimp only at eq
  split at eq
  · cases eq; exact pre
  next notStatic =>
    split at eq
    · cases eq; exact pre
    split at eq
    · cases eq; exact pre
    let u := ServiceReserve.atQuery p pc site head xs
    have h : Open code u := ⟨img, owner, Gate.acquired p, Bool.eq_false_iff.mpr notStatic⟩
    exact query (k:=fun q => cont q (EVM.read 32 q.cpu.memory)) shared
      (fun q => next q _) h pre eq

omit shared in
/-- The checked price branch only meters local instructions. -/
theorem priced {d : Snapshot} (step : ∀ q n, Guarded code q (cont q n)) :
    Guarded code p (ServiceQuoteResult.priced j d dir e reject exit resume head xs cont p n) := by
  unfold ServiceQuoteResult.priced
  cases ServiceQuoteResult.quote d dir e n with
  | failure => exact deny
  | success x =>
    exact timed (step _ x)

/-- Compose local gas checks and call primitives until a return or
    rejection. An unrecognised effect leaves a proof obligation. -/
macro "guard_effects " h:ident : tactic =>
  `(tactic|
    (repeat' first
      | exact deny
      | exact final
      | (apply send $h; intro)
      | (apply transfer $h; intro)
      | (apply query $h; intro)
      | apply timed))

variable {x : Nat}

theorem settled :
    Guarded code p (ServiceSettlement.outcome raw deps code reject out perform gas sendEth collect
      ethPaid tokenPaid j token to dir e limit p x) := by
  unfold ServiceSettlement.outcome ServiceSettlement.settle
  dsimp only [ServiceReceipt.refundResult,ServicePayout.refundThen]
  split <;> guard_effects shared

theorem trade (img : image p = code) (owner : p.env.codeAt = p.env.owner)
    (pre : Safe p.env.owner p.observations)
    (eq : ServiceQuoteResult.outcome j p token pc reject exit site resume dir e head xs
      (ServiceSettlement.outcome raw deps code reject out perform gas sendEth collect ethPaid
        tokenPaid j token to dir e limit) = some o) :
    Safe p.env.owner o.observed :=
  reserve shared (fun _ _ => priced (fun _ _ => settled shared)) img owner pre eq

omit shared in
theorem entered {f : World.Frame} {ok : Prop} {body : Nat → Option Outcome}
    (hit : ServiceReplay.Entered j f ok body) (ran : run j f = some o)
    (check : ∀ g, body g = some o → Safe f.owner o.observed) :
    Safe f.owner o.observed := by
  obtain ⟨g,eq⟩ := hit
  rw [ran] at eq
  have empty (h : o.observed = []) : Safe f.owner o.observed := by
    rw [h]; exact ServiceReplay.Protection.noCalls .gated j _
  have step := eq.symm
  repeat' first
    | (apply empty; follow_observations step; done)
    | (payment_op step is ite; split at step)
    | exact check g step

end FormalEVM.IR.Auto.Observations

import FormalEVM.IR.Auto.ServiceRouteObservations
import FormalEVM.IR.Auto.ServiceLiquidityHistory

/-! Feed checked replies to the observation checker. A continuation may be
    specified only at actual answers. Outside that domain, it cannot supply
    an execution. Provisional writes affect storage but leave the gate held. -/
namespace FormalEVM.IR.Auto.Observations
open World World.Execution Market ServicePaymentResult ServiceLiquidityEntry
open ServiceQuoteResult (Answer)
open ServiceLPSettlement (Replies)
open scoped Classical
set_option maxRecDepth 18000
set_option maxHeartbeats 400000

variable {code : EVM.Bytes} {j : State} {f : World.Frame} {p : Process} {o : Outcome}
  {token factory : Address} {live : LP.Scope} {st : DSL.State}
  {raw : List Nat} {perform reject gas pc issued removed x n : Nat}
  {reply : Replies} {k : Process → Option Outcome} {seed : ServiceSeed.Site}

theorem storage {spent need : Nat} {dst : EVM.Frame} {s : EVM.Storage.State}
    (step : ∀ q, Guarded code q (k q)) :
    Guarded code p (Exact.low j p need (k (applyStorage p spent dst s))) := by
  apply low
  intro h pre o eq
  exact step (applyStorage p spent dst s) ⟨h.img,h.direct,h.busy,h.rw⟩ pre eq

theorem provisional {dst : EVM.Frame} {s : EVM.Storage.State} {pay : Replies}
    (receipt : ServiceLPSettlement.Provisional code p dst s live st pay reply)
    (step : ∀ q, Guarded code q (pay j q)) : Guarded code p (reply j p) := by
  obtain ⟨_,_,_,spent,need,_,ran⟩ := receipt
  rw [ran j]
  exact storage step

theorem quoted {fee shares : Nat} {price : Option (Nat × Nat)}
    {post : Process → Nat → Nat → Prop}
    (receipt : ServiceLPSettlement.Priced p fee reject pc shares price post reply)
    (step : ∀ q x y, post q x y → Guarded code q (reply j q)) :
    Guarded code p (reply j p) := by
  unfold ServiceLPSettlement.Priced at receipt
  cases price with
  | none => rw [receipt j]; exact deny
  | some pair =>
    obtain ⟨x,y⟩ := pair
    rw [receipt.1 j]
    exact timed (step _ _ _ receipt.2)

variable (shared : ServicePayout.Shared code reject perform gas)
include shared

theorem checkedRead {site : ServiceReserve.Site} {settle : Process → Nat → Replies → Prop}
    (receipt : ReadResult code j p token pc site n (some o) settle)
    (step : ∀ q v replies, settle q v replies → Guarded code q (replies j q))
    (img : image p = code) (owner : p.env.codeAt = p.env.owner)
    (pre : Safe p.env.owner p.observations) : Safe p.env.owner o.observed := by
  obtain ⟨replies,invoke,post⟩ := receipt
  let cont := fun q v => if Answer code p token pc site n [] q v then replies j q else none
  have eq := invoke cont (fun q v ok => (ite_eq_left ok).symm)
  refine reserve shared ?_ img owner pre eq.symm
  intro q v
  unfold cont
  split
  next ok => exact step q v replies (post _ _ ok)
  · intro _ _ _ eq; contradiction

omit shared in
theorem seedReply (step : ∀ q, Guarded code q (k q)) :
    Guarded code p (ServiceSeed.reply j p seed x k) := by
  unfold ServiceSeed.reply
  dsimp only
  split
  · exact timed (storage step)
  · exact deny

theorem seedInvoke (step : ∀ q, Guarded code q (k q)) :
    Guarded code p (ServiceSeed.invoke j p factory token seed k) := by
  intro h pre o eq
  unfold ServiceSeed.invoke at eq
  split at eq
  · cases eq; exact pre
  split at eq
  · rw [rejected eq]; exact pre
  obtain ⟨a,ran,eq⟩ := Option.bind_eq_some_iff.mp eq
  obtain ⟨keep,added⟩ := staticChild shared ran h pre [seed.registry]
  dsimp only at eq
  split at eq
  · rw [rejected eq]; exact added
  · exact timed (seedReply step) keep added eq

theorem seedOutcome (step : ∀ q, Guarded code q (k q))
    (img : image p = code) (owner : p.env.codeAt = p.env.owner)
    (pre : Safe p.env.owner p.observations)
    (eq : ServiceSeed.outcome j p seed factory token k = some o) :
    Safe p.env.owner o.observed := by
  unfold ServiceSeed.outcome ServiceSeed.low at eq
  split at eq
  · cases eq; exact pre
  next notStatic =>
    split at eq
    · cases eq; exact pre
    split at eq
    · cases eq; exact pre
    have h : Open code (ServiceSeed.registryCall p seed token) :=
      ⟨img,owner,Gate.acquired p,Bool.eq_false_iff.mpr notStatic⟩
    exact seedInvoke shared step h pre eq

theorem charge {xs : List Nat} (cont : ∀ q, Guarded code q (k q)) :
    Guarded code p (ServiceCharge.outcome j p perform gas issued x token xs k) :=
  timed (transfer shared cont)

theorem payToken {xs : List Nat} {deps : DSL.Service.Imports} {y : Nat} :
    Guarded code p (ServiceLiquidityPay.payToken raw deps code perform gas removed x y xs j token p) :=
  timed (transfer shared fun _ => final)

variable {b : Branch} {queryAt added withdrawn refund : Nat}
  {adds removes : List Liquidity.Replay.Bound} {costs : GuardCosts}
  {deposit withdraw : ServiceReserve.Site} {valid : DSL.Exchange.Valid st}

/-- Derive the continuation from the shape of a guarded provisional write.
    Keep the price expression opaque while matching the receipt. -/
macro "guard_provisional" : tactic =>
  `(tactic|
    (intro _ _ _ post
     dsimp only [ServiceMoreIssue.Result,ServiceRedemption.Result] at post
     with_reducible refine quoted post ?_
     intro _ _ _ bounded
     with_reducible split at bounded
     rotate_left
     · rw [bounded _]
       exact deny
     dsimp only [ServiceMoreIssue.Payment,ServiceRedemption.Payment] at bounded
     with_reducible refine provisional bounded ?_
     intro))

/-- Apply the checked write only on admitted price paths. A failed
    precondition on the local price returns the unchanged observation list. -/
theorem liquidity (receipt : Receipt raw code seed queryAt reject deposit withdraw added
    withdrawn refund perform gas removed adds removes costs j live st valid b p (some o))
    (img : image p = code) (owner : p.env.codeAt = p.env.owner)
    (pre : Safe p.env.owner p.observations) : Safe p.env.owner o.observed := by
  cases b <;> dsimp only [Receipt] at receipt
  · refine seedOutcome shared ?_ img owner pre (Eq.symm receipt)
    intro
    exact charge shared fun _ => final
  all_goals
    with_reducible refine checkedRead shared receipt ?_ img owner pre
    guard_provisional
  · with_reducible exact charge shared fun _ => final
  · with_reducible exact send shared fun _ => payToken shared

variable {first add remove : Nat} {l : ServiceLiquidityEntry.Layout} {h : ServiceReplay.Header} {z : Cut}

omit shared in
theorem completed {finish : Process → Option Outcome → Prop}
    (path : Completed code j f first add remove l h b z finish)
    (ran : run j f = some o) (owner : f.codeAt = f.owner)
    (cont : ∀ p, finish p (some o) → image p = code → p.env.codeAt = p.env.owner →
      Safe p.env.owner p.observations → Safe p.env.owner o.observed) :
    Safe f.owner o.observed := by
  have empty : Safe f.owner [] := ServiceReplay.Protection.noCalls .gated j _
  obtain ⟨g,_,out,eq,proceed⟩ := path
  rw [eq] at ran
  unfold ServiceLiquidityEntry.outcome at ran
  split at ran
  · cases ran; rw [Gate.refusal_empty]; exact empty
  next free =>
    split at ran
    next pass =>
      split at ran
      · cases ran; exact empty
      next paid =>
        change out = some o at ran
        obtain ⟨ready,receipt⟩ := proceed free pass (Bool.eq_false_iff.mpr (fun h => paid (.inl h)))
          (Nat.le_of_not_lt (fun h => paid (.inr h)))
        rw [ran] at receipt
        exact cont _ receipt ready.img owner empty
    · rw [rejected ran]; exact empty

end FormalEVM.IR.Auto.Observations

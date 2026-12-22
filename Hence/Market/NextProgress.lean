import Hence.IR.Auto.ServiceProgress
import Hence.Market.NextInteraction
import Hence.Market.TransferProgress
import Hence.Market.LiquidityProgress
import Hence.Market.RouteProgress

/-! One sufficient next-receipt check after an audited prefix. The gate
    precedes dispatch. Empty calldata belongs to receive, even though its
    zero-padded first word would also look like an unknown selector. -/
namespace Hence.Market.Replay.Next
open IR.Auto IR.Auto.ServiceReplay World World.Execution
set_option maxRecDepth 32000
set_option maxHeartbeats 900000

inductive Group where
  | locked | miss | receive | localCall | swap | route | liquidity | quote
  deriving DecidableEq, BEq

private def groups : List (Operation × Group) :=
  ((Exchange.rows.take 12).map fun m => (Operation.base m,.localCall)) ++
  (swapRows.map (·,.swap)) ++ (routeRows.map (·,.route)) ++
  (liquidityRows.map (·,.liquidity)) ++ (quoteRows.map fun x => (quoteOp x,.quote))

def selectors := groups.map fun x => (x.1.row.tag,x.2)

/-- The partition is tied to dispatch in the installed image, with no
    omitted selector, duplicate selector or priority between named groups. -/
theorem partition :
    (selectors.map Prod.fst).Perm (plan.methods.map IR.Bucket.Method.tag) ∧
    (selectors.map Prod.fst).Nodup := by
  have rows : groups.map Prod.fst = methods := by decide +kernel
  have tags : (selectors.map Prod.fst).Perm (plan.methods.map IR.Bucket.Method.tag) := by
    have h := (rows ▸ grouped : (groups.map Prod.fst).Perm Operation.all)
    rw [← Operation.table]
    simpa only [selectors,List.map_map,Function.comp_def] using h.map (fun x => x.row.tag)
  exact ⟨tags,tags.nodup_iff.mpr (IR.GatedBucket.distinct checked).1⟩

def classify (j : State) (f : Frame) : Group :=
  if j.ledger.state.transient f.owner 0 ≠ 0 then .locked
  else if f.data.isEmpty then .receive
  else (selectors.lookup (IR.Region.sig (Pure.input f))).getD .miss

/-- The static swap check considers every potential recipient. If it
    declines, probe only the actual path of a selected swap. Both this
    fallback and the route probe can execute the whole frame, including
    child calls. Neither requires a successful return. -/
def checkNext (who : List Nat) (owner : Address) (k : State) (i : Request) : Bool :=
  eligible who owner k i &&
    match classify (i.credit k) i.frame with
    | .locked | .miss => (Series.denied plan owner k i).isSome
    | .localCall => (locals owner k i).isSome
    | .receive => checkSwap who owner k i
    | .swap => checkSwap who owner k i ||
        ((swapArm i.frame).isSome && Coverage.Suffix.checks 1024 (i.credit k) i.frame)
    | .route => checkRoute who owner k i
    | .liquidity => checkLiquidity who owner k i
    | .quote => quoteCovered (i.credit k) i.frame

def Definite (who : List Nat) (owner : Address) (k : State) : Prop :=
  ∀ i, checkNext who owner k i = true →
    ∃ o, interaction who owner k i = some (some o) ∧
      driveJournal k [i] = some ([i.record k o],i.settle k o)

private theorem locals_defined {owner : Address} {k : State} {i : Request} :
    locals owner k i ≠ some none := by
  intro bad
  unfold locals at bad
  split at bad
  · obtain ⟨m,_,hit⟩ := Option.bind_eq_some_iff.mp bad
    exact Segment.gated_defined hit
  · contradiction

/-- The probe establishes existence of the receipt. The selected model
    supplies the forecast, even when its result is a revert or exception. -/
private theorem probeCovers {who : List Nat} {owner : Address} {k : State} {i : Request}
    {n : Nat} {r : Option (Option Outcome)} (ok : eligible who owner k i = true)
    (hit : r.isSome = true) (pass : Coverage.Suffix.checks n (i.credit k) i.frame = true) :
    Series.Covers k i r := by
  obtain ⟨o,ran⟩ := Coverage.Suffix.total pass
  have paid := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  exact ⟨hit,by simp [driveJournal,paid,ran]⟩

theorem definite {who : List Nat} {owner : Address} {k : State}
    (img : k.ledger.code owner = code) (native : World.Calls.precompile owner = false)
    (prices : Quotes who owner k) (trades : Transfers who owner k)
    (paths : Routed who owner k) (lp : Positions who owner k)
    (sound : Series.Sound k (interaction who owner k)) : Definite who owner k := by
  intro i pass
  obtain ⟨ok,hit⟩ := Bool.and_eq_true_iff.mp pass
  apply sound.definite
  simp only [interaction,Series.Covers.orElse]
  cases arm : classify (i.credit k) i.frame <;> rw [arm] at hit
  case locked | miss =>
    exact .inl ((Series.denied_sound checked img native).covers hit Series.denied_defined)
  case localCall => exact .inr (.inl ((locals_sound img native).covers hit locals_defined))
  case receive =>
    obtain ⟨o,found,ran,_⟩ := trades i hit
    exact .inr (.inr (.inl (.ofReceipt found ran)))
  case swap =>
    refine .inr (.inr (.inl ?_))
    rcases Bool.or_eq_true_iff.mp hit with quick | probe
    · obtain ⟨o,found,ran,_⟩ := trades i quick
      exact .ofReceipt found ran
    obtain ⟨selected,pass⟩ := Bool.and_eq_true_iff.mp probe
    obtain ⟨row,sel⟩ := Option.isSome_iff_exists.mp selected
    exact probeCovers ok (by rw [swap_selected ok sel]; rfl) pass
  case route =>
    obtain ⟨o,found,ran,_⟩ := paths i hit
    exact .inr (.inr (.inr (.inl (.ofReceipt found ran))))
  case liquidity =>
    obtain ⟨o,found,ran,_⟩ := lp i hit
    exact .inr (.inr (.inr (.inr (.inl (.ofReceipt found ran)))))
  case quote =>
    have h : Series.Sound k (quote who owner k) := prices
    obtain ⟨found,defined⟩ := quote_defined ok hit
    exact .inr (.inr (.inr (.inr (.inr (h.covers found defined)))))

end Hence.Market.Replay.Next

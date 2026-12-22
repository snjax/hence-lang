import Hence.IR.Auto.ServiceForecast
import Hence.Market.NextQuote
import Hence.Market.NextRoute
import Hence.Market.NextLiquidity
import Hence.Market.NextLocal
import Hence.Market.LocalSegments

/-! Select a verified parent model for a direct call. Each candidate may
    decline. A recognized call with an unsupported child is final. -/
namespace Hence.Market.Replay.Next
open IR.Auto IR.Auto.ServiceReplay World World.Execution
set_option maxRecDepth 32000
set_option maxHeartbeats 900000

/-- The five method groups cover the named DSL endpoints with their multiplicities.
    The empty-calldata receiver is handled separately by the direct swap model. -/
def methods := (Exchange.rows.take 12).map Operation.base ++ swapRows ++ routeRows ++
  liquidityRows ++ quoteRows.map quoteOp

theorem grouped : methods.Perm Operation.all := by decide +kernel
theorem surface : (methods.map Operation.endpoint).Perm DSL.Exchange.Full.program.endpoints :=
  (grouped.map _).trans Operation.surface

/-- The same path includes dispatch and each local segment. The upper limit
    counts segments, independently of frame gas. Exceeding it declines. -/
private def localBody (m : Exchange.Method) : Segment.Body code := fun i e s g =>
  if hit : IR.Region.sig i = (arm m).tag then
    Segment.drive localSegments g 32 .empty (guarded hit e s)
  else none

/-- Local selectors, including their malformed input branches, have a
    complete receipt model independent of the abstract LP projection. -/
def locals (owner : Address) (k : State) (i : Request) : Option (Option Outcome) :=
  if i.frame.codeAt == owner && i.frame.owner == owner && decide (i.payable k) then
    let tag := IR.Region.sig (Pure.input i.frame)
    ((Exchange.rows.take 12).find? (fun m => (Exchange.entry m).tag == tag)).bind
      fun m => Segment.gated (localBody m) (i.credit k) i.frame
  else none

theorem locals_sound {owner : Address} {k : State}
    (img : k.ledger.code owner = code) (native : World.Calls.precompile owner = false) :
    Series.Sound k (locals owner k) := by
  intro i r hit
  unfold locals at hit
  split at hit
  next ok =>
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    obtain ⟨m,_,got⟩ := Option.bind_eq_some_iff.mp hit
    have ran := Segment.correct installed (by rw [i.images,ok.1.1,img])
      (by rw [ok.1.1,native]) got
    cases r <;> simp [driveJournal,ok.2,ran]
  next => contradiction

def interaction (who : List Nat) (owner : Address) (k : State) (i : Request) :=
  Series.denied plan owner k i <|> locals owner k i <|> swap who owner k i <|> route who owner k i <|>
    liquidity who owner k i <|> quote who owner k i

theorem combined {who : List Nat} {owner : Address} {k : State}
    (img : k.ledger.code owner = code) (native : World.Calls.precompile owner = false)
    (a : Swaps who owner k) (b : Routes who owner k) (c : LiquidityCalls who owner k)
    (d : Quotes who owner k) : Series.Sound k (interaction who owner k) :=
  Series.Sound.orElse (Series.denied_sound checked img native)
    (Series.Sound.orElse (locals_sound img native)
      (Series.Sound.orElse a (Series.Sound.orElse b (Series.Sound.orElse c d))))

end Hence.Market.Replay.Next

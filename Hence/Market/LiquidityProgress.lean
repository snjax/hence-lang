import Hence.Market.Exact.Progress
import Hence.Market.NextLiquidity

/-! Definite outcomes for changes to pool shares. Check the registry only
    for a first deposit, and the ETH receiver only for a withdrawal. A
    failed read or payment still produces a receipt and rolls back. -/
namespace Hence.Market.Liquidity
open World World.Execution Market.Exact
set_option maxRecDepth 48000
set_option maxHeartbeats 175000
attribute [local irreducible] run project Exact.low Gate.rejected Exact.query Exact.send Exact.token
attribute [local irreducible] receiver leaf factoryRead withdraw deposit

variable {j : State} {p : Process} {f : Frame} {asset : Address} {s : DSL.State}
    {k : Process → Option Outcome}

private theorem routeClosed {pc : Nat} (done : Closed j (k (entered j f pc))) :
    Closed j (routeResult j f pc k) := by
  unfold routeResult
  split
  · split
    · exact .exception
    · exact done
  · unfold Gate.refusal
    split
    · exact .exception
    · exact ⟨_,rfl,.inr ⟨rfl,.inl rfl⟩⟩

private theorem passClosed {t : Checkpoint} {active : Bool}
    (done : Closed j (k (marked p t))) : Closed j (pass j p t active k) := by
  unfold pass
  split
  · split
    · exact .exception
    · exact done
  · exact .rejected

private theorem fetchClosed {n ret : Nat} (ok : leaf p.journal.ledger.code asset = true)
    (done : ∀ q, q.journal.ledger.code = p.journal.ledger.code → q.env.sender = p.env.sender →
      Closed j (k q)) : Closed j (fetchResult j p asset n ret k) :=
  .low (.low (.query ok done))

/-- The check covers all possible replies, even when the given request
    will actually fail an earlier guard. -/
def children (j : State) (f : Frame) (s : DSL.State) (add : Bool) : Bool :=
  let asset := Route.Costed.address (DSL.Exchange.token s)
  leaf j.ledger.code asset && if add then
    DSL.LP.supply s != 0 ||
      factoryRead j.ledger.code (Route.Costed.address (DSL.Exchange.factory s)) asset
  else receiver j.ledger.code f.sender

private theorem storeSender {gas cpu st} :
    (applyStorage p gas cpu st).env.sender = p.env.sender := rfl

private theorem nextSender {gas cpu} :
    (next p gas cpu j).env.sender = p.env.sender := rfl

private theorem markedSender {t : Checkpoint} {pc : Nat} :
    (marked (entered j f pc) t).env.sender = f.sender := by
  rw [marked,Gate.acquire,Gate.write,nextSender,Checkpoint.after,storeSender,entered,nextSender]
  rfl

private theorem markedCode {t : Checkpoint} {pc : Nat} :
    (marked (entered j f pc) t).journal.ledger.code = j.ledger.code := rfl

private theorem finishAdd {tokens shares tail}
    (ok : leaf p.journal.ledger.code asset = true) :
    Closed j (settleAdd j p asset tokens shares tail) :=
  .transfer ok fun _ => .returned

private theorem finishRemove {eth tokens shares m}
    (ok : leaf p.journal.ledger.code asset = true)
    (paid : receiver p.journal.ledger.code p.env.sender = true) :
    Closed j (settleRemove j p asset eth tokens shares m) :=
  .send paid fun _ eq => .low (.transfer (eq.symm ▸ ok) fun _ => .returned)

private theorem afterWrites {eth tokens shares m a b c d e g}
    (ok : leaf p.journal.ledger.code asset = true)
    (paid : receiver p.journal.ledger.code p.env.sender = true) :
    Closed j (settleRemove j (applyStorage (applyStorage p a b c) d e g) asset eth tokens shares m) := by
  refine finishRemove ok ?_
  rw [storeSender,storeSender]
  exact paid

private theorem withdrawal {m r}
    (ok : leaf p.journal.ledger.code asset = true)
    (paid : receiver p.journal.ledger.code p.env.sender = true) :
    Closed j (withdrawChoice j s p asset m r) := by
  unfold withdrawChoice
  split
  · exact .rejected
  simp only [burnResult]
  split
  · exact .low (.low (.low (afterWrites ok paid)))
  · exact .low .rejected

theorem closed {add : Bool} (ok : children j f s add = true) :
    Closed j (Replay.Next.position j f s add) := by
  unfold Replay.Next.position
  dsimp only
  obtain ⟨token,extra⟩ := Bool.and_eq_true_iff.mp ok
  split
  next deposit =>
    rw [ite_eq_left deposit] at extra
    refine routeClosed (passClosed ?_)
    split
    next fresh =>
      simp only [fresh,bne_self_eq_false,Bool.false_or] at extra
      refine .low (.registry extra ?_)
      intro q n eq
      unfold issueResult
      split
      · exact .low (.low (finishAdd (eq.symm ▸ token)))
      · exact .rejected
    · refine fetchClosed token ?_
      intro q eq _
      unfold depositResult
      split
      · exact .rejected
      simp only [moreResult]
      split
      · exact .low (.low (.low (finishAdd (eq.symm ▸ token))))
      · exact .low .rejected
  next withdraw =>
    rw [ite_eq_right withdraw] at extra
    refine routeClosed (passClosed (fetchClosed token ?_))
    intro q eq sender
    rw [markedCode] at eq
    apply withdrawal (eq.symm ▸ token)
    rw [eq,sender,markedSender]
    exact extra

end Hence.Market.Liquidity

namespace Hence.Market.Replay.Next
open IR.Auto.ServiceReplay World World.Execution
attribute [local irreducible] run project position
set_option maxRecDepth 30000

def checkLiquidity (who : List Nat) (owner : Address) (k : State) (i : Request) : Bool :=
  eligible who owner k i && (liquidityRow i.frame).any fun
    | .liquidity add => Liquidity.children (i.credit k) i.frame (projected (i.credit k) i.frame) add
    | _ => false

def Positions (who : List Nat) (owner : Address) (k : State) : Prop :=
  ∀ i, checkLiquidity who owner k i = true →
    ∃ o, liquidity who owner k i = some (some o) ∧
      driveJournal k [i] = some ([i.record k o],i.settle k o) ∧ Exact.Terminal (i.credit k) o

theorem positions {who : List Nat} {owner : Address} {k : State}
    (h : LiquidityCalls who owner k) : Positions who owner k := by
  intro i pass
  obtain ⟨ok,covers⟩ := Bool.and_eq_true_iff.mp pass
  cases sel : liquidityRow i.frame with
  | none => simp only [sel,Option.any_none,Bool.false_eq_true] at covers
  | some op =>
    rw [sel,Option.any_some] at covers
    cases op with
    | liquidity add =>
      obtain ⟨o,done,exit⟩ := Liquidity.closed covers
      have result : liquidity who owner k i = some (some o) := by
        simp only [liquidity,runForecast,ok,↓reduceIte,evaluateLiquidity,sel,Option.bind_some,done]
      exact ⟨o,result,h i (some o) result,exit⟩
    | _ => contradiction

end Hence.Market.Replay.Next

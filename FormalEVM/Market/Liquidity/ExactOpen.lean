import FormalEVM.Market.Liquidity.ExactFactory
import FormalEVM.Market.Liquidity.ExactQuery
import FormalEVM.Market.Liquidity.Core

/-! Metered add and remove bodies include the short-calldata and static
    paths. The caller handles selector matching and the initial lock read. -/
namespace FormalEVM.Market.Liquidity
open World World.Execution
open DSL.Exchange (token factory)
open DSL.LP (supply)
set_option maxHeartbeats 500000
set_option maxRecDepth 48000

def pass (j : State) (p : Process) (t : Checkpoint) (active : Bool)
    (k : Process → Option Outcome) :=
  if active then
    if p.env.readOnly = true ∨ p.env.gas < t.gas + 105 then some ⟨j,.exception,0,p.observations⟩
    else k (marked p t)
  else Gate.rejected j p (t.gas+5)

theorem pass_eq (j : State) (p : Process) (t : Checkpoint) (active : Bool)
    (k : Process → Option Outcome)
    (cont : active = true → p.env.readOnly = false → eval j (marked p t) = k (marked p t)) :
    admit j p t active = pass j p t active k := by
  unfold pass admit
  split
  next go =>
    split
    · rfl
    next ok => exact cont go (Bool.eq_false_iff.mpr (fun yes => ok (.inl yes)))
  · rfl

def addResult (j : State) (s : DSL.State) (p : Process) (target asset : Address) :=
  pass j p (deposit p) (addReady p s) fun q =>
    if supply s = 0 then freshCall j q target asset else moreCall j s q asset

def removeResult (j : State) (s : DSL.State) (p : Process) (asset : Address) :=
  pass j p (withdraw p) (removeReady p s) fun q => lessCall j s q asset

variable {o : Origin} {p : Process} {asset target : Address} {sel : Nat}

theorem markedDepositExact {t : Checkpoint} (h : Start o p)
    (live : Live o (marked p t) o.source)
    (pc : (marked p t).cpu = {depositHit (supply o.source) with
      pc := (depositHit (supply o.source)).pc + 4})
    (coin : token o.source = asset.val) (fac : factory o.source = target.val) :
    eval o.entry (marked p t) =
      if supply o.source = 0 then freshCall o.entry (marked p t) target asset
      else moreCall o.entry o.source (marked p t) asset := by
  have bound : cash (marked p t) < EVM.modulus := h.funds.balance
  have paid : (marked p t).env.value ≤ cash (marked p t) := h.funds.payment
  split
  next empty =>
    rw [depositHit,ite_eq_left empty] at pc
    exact freshCallExact live pc bound empty coin fac
  next full =>
    rw [depositHit,ite_eq_right full] at pc
    exact moreCallExact live pc bound paid coin

theorem markedWithdrawExact {t : Checkpoint} (h : Start o p)
    (live : Live o (marked p t) o.source) (pc : (marked p t).cpu = ⟨1821,[supply o.source],[]⟩)
    (coin : token o.source = asset.val) :
    eval o.entry (marked p t) = lessCall o.entry o.source (marked p t) asset := by
  have bound : cash (marked p t) < EVM.modulus := h.funds.balance
  exact lessCallExact live pc bound coin

theorem addExact (h : Start o p) (cpu : p.cpu = ⟨1501,[sel],[]⟩)
    (coin : token o.source = asset.val) (fac : factory o.source = target.val) :
    eval o.entry p = addResult o.entry o.source p target asset := by
  rw [depositOpen h.img cpu h.rep]
  unfold addResult
  apply pass_eq
  intro go rw
  have cl := depositClass h.rep
  exact markedDepositExact h (h.mark rw cl) (marked_cpu cl go) coin fac

theorem removeExact (h : Start o p) (cpu : p.cpu = ⟨1774,[sel],[]⟩)
    (coin : token o.source = asset.val) :
    eval o.entry p = removeResult o.entry o.source p asset := by
  rw [withdrawOpen h.img cpu h.rep]
  unfold removeResult
  apply pass_eq
  intro go rw
  have cl := withdrawClass h.rep
  exact markedWithdrawExact h (h.mark rw cl) (marked_cpu cl go) coin

end FormalEVM.Market.Liquidity

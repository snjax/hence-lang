import PoolAssets
import FormalEVM.Token.MoveBound

/-! A cold CALL and the maximum ERC-20 transfer cost, including the 63/64
    gas cap. Every statement is about a child in the actual parent frame. -/
namespace FormalEVM.Bridge.ERC20.Pool
open Ethereum (State UInt256 AccountAddress)
open FormalEVM.EVM
open FormalEVM.Token
open FormalEVM.V1 (Packet Asset Child)
open Slots.Message (Request Settles)
open Slots.Token.Runtime (rt)
open Pure.Static (grant price)
set_option maxHeartbeats 1100000
set_option maxRecDepth 17000

variable {s : State} {p : Packet} {coin other : AccountAddress}
  {tail : List UInt256} {z z' : DSL.State} {ka : Scope}

def Authorized (p : Packet) (a a' : DSL.State) :=
  Child a (method p.method).name p.args a'

private theorem cap {e : Storage.Env} {st : Storage.State}
    (valid : Asset z) (rep : Represents ka st z)
    (layout : Covers ka p.input e p.method) (fits : p.amount < modulus)
    (pool : e.caller = 256) (rw : e.static = false) :
    MaxGas.Complete p.input e st := by
  have dec := p.decodes fits
  have caller : e.caller ≠ 0 := by omega
  rw [Packet.method] at dec layout
  split at dec
  next yes =>
    rw [ite_eq_left yes] at layout
    have eq := rep _ layout.2.1
    simp only [Cell.Matches,Cell.key,Cell.slot] at eq
    apply MaxGas.transferFrom dec st caller rw
    rw [eq]
    exact (valid.reachable.valid.2 _ _).1
  next => exact MaxGas.transfer dec st caller rw

theorem fundedTransfer {e : Storage.Env} {st : Storage.State} {gas : Nat}
    (valid : Asset z) (rep : Represents ka st z)
    (layout : Covers ka p.input e p.method) (fits : p.amount < modulus)
    (pool : e.caller = 256) (rw : e.static = false)
    (permit : Authorized p z z') (funds : MaxGas.reserve ≤ gas) :
    ∃ cost post, cost ≤ MaxGas.reserve ∧
      Storage.run Token.code p.input e gas st = (.done false (write 32 1) (gas-cost),post) := by
  have bound := cap valid rep layout fits pool rw
  obtain ⟨events,step⟩ := permit
  have actual : Admits p.method p.input e z ⟨.success 1,events⟩ z' := by
    rw [Admits,p.amount_args fits,pool,rw]
    exact step
  obtain ⟨out,next,unique,r⟩ := methodCorrect _ (p.decodes fits) valid.reachable
    (by rw [pool];decide) rep layout
  obtain ⟨rfl,rfl⟩ := (unique _ _).mp actual
  have kind : (method p.method).output = .bool := by rw [Packet.method];split <;> rfl
  rw [kind] at r
  cases r with
  | @commit _ _ _ _ post cost need encoded _ _ _ le run =>
    cases encoded
    have small : need ≤ MaxGas.reserve := by
      by_contra short
      unfold MaxGas.Complete at bound
      rw [run,ite_eq_left (Nat.lt_of_not_ge short)] at bound
      exact bound rfl
    exact ⟨cost,post,le.trans small,(run gas).trans (ite_eq_right (Nat.not_lt_of_ge (small.trans funds)))⟩

private theorem cold (s : State) (coin : AccountAddress) : price s coin ≤ 2600 := by
  unfold price
  split <;> decide

theorem Ready.forwarded (h : Ready s p coin other tail) (funds : 37700 ≤ gas s) :
    2 + price s coin ≤ gas s ∧ MaxGas.reserve ≤ (child p coin tail s).gas.toNat := by
  have bound := cold s coin
  refine ⟨by omega,?_⟩
  rw [h.env.2.2.2,grant]
  have spent : gas (atCall s) = gas s - 2 := Ethereum.Sat256.subNat_toNat _ _
  rw [spent]
  change 34500 ≤ gas s - 2 - price s coin - (gas s - 2 - price s coin) / 64
  omega

private theorem consumed (h : Ready s p coin other tail) {cost : Nat} {t : State}
    (hr : raw p coin tail s = (t.accountMap,t.machineState.gasAvailable.toUInt256,t.substate,
      true,Pure.packed (write 32 1)))
    (paid : gas t = (child p coin tail s).gas.toNat - cost) (small : cost ≤ MaxGas.reserve) :
    gas s ≤ gas (after p coin tail s) + 37102 := by
  let c := site p coin tail
  change gas s ≤ ((s.machineState.gasAvailable.subNat 2).subNat
    (grant (atCall s) c.target + price (atCall s) c.target -
      (raw p coin tail s).2.1.toNat)).toNat + 37102
  rw [hr,Ethereum.Sat256.subNat_toNat,Ethereum.Sat256.subNat_toNat]
  have fees : price (atCall s) c.target = price s coin := by unfold c; rw [target]; rfl
  have quota : (child p coin tail s).gas.toNat = grant (atCall s) c.target := by
    unfold c; rw [target]; exact h.env.2.2.2
  rw [fees,←quota]
  change gas s ≤ gas s - 2 - (_ + _ - gas t) + 37102
  rw [paid]
  have bound := cold s coin
  unfold MaxGas.reserve at small
  omega

/-- The token DSL grants the requested transfer. Both the CALL status and
    the ABI test succeed, leaving a lower bound on the parent's budget. -/
theorem Ready.funded (h : Ready s p coin other tail)
    (rw : s.executionEnv.perm = true) (depth : s.executionEnv.depth < 1024)
    (valid : Asset z) (before : Book ka s.accountMap coin z) (coverage : Tracks ka p.sender.val)
    (permit : Authorized p z z') (funds : 37700 ≤ gas s) :
    2 + price s coin ≤ gas s ∧ Pass p coin tail s ∧
      gas s ≤ gas (after p coin tail s) + 37102 := by
  let q := child p coin tail s
  obtain ⟨afford,room⟩ := h.forwarded funds
  have own : (q.start rt).executionEnv.codeOwner = coin := h.env.2.1
  have state : Resident ka (q.start rt) z := Book.resident before own
  have pool : p.pool = 256 := h.pool.symm.trans h.self
  have caller : (Slots.env (q.start rt)).caller = 256 := by
    change (child p coin tail s).source.val = 256
    rw [h.env.1,pool]; rfl
  have mutable : (Slots.env (q.start rt)).static = false := by
    change (!s.executionEnv.perm) = false
    rw [rw];rfl
  have layout := coverage.covers caller pool h.amount
  have rep : Represents ka (Slots.project (q.start rt)) z := state.2
  obtain ⟨cost,post,le,run⟩ :=
    fundedTransfer valid rep layout h.amount caller mutable permit room
  have machine : Settles q rt (q.localRun rt) := h.callStep.machine
  have check : q.localRun rt = (.done false (write 32 1) (q.gas.toNat-cost),post) := by
    dsimp only [Request.localRun,q]
    rw [h.wire]; exact run
  rw [check] at machine
  obtain ⟨t,paid,_,_,_,_,send⟩ := machine
  have hr : raw p coin tail s = q.send := by
    rw [raw,Site.reply,ite_eq_left (show (atCall s).executionEnv.depth < 1024 from depth)]
    rfl
  exact ⟨afford,(h.accepts (hr.trans send) rfl rfl).1,consumed h (hr.trans send) paid le⟩

end FormalEVM.Bridge.ERC20.Pool

import FormalEVM.IR.Auto.ServiceQuoteResult
import FormalEVM.IR.Auto.ServiceProportion
import FormalEVM.Market.Liquidity.Replay
import FormalEVM.World.GatedStorage

/-! Join a decoded reserve to the checked two-quotient kernel and lift a
    settlement path into World. Both continuations use the actual process:
    in particular, the payment sees the new storage and the remaining gas. -/
namespace FormalEVM.IR.Auto.ServiceLPSettlement
open EVM World.Execution
open World hiding Bytes
open Market ServiceQuoteResult
open DSL.LP (supply)
open DSL.Exchange.Full.Liquidity (proportion)
open Exchange.Proportion (fee)
set_option maxRecDepth 12000
set_option maxHeartbeats 300000

variable {code : Bytes} {p b : Process} {token : Address} {live : LP.Scope} {st : DSL.State}
  {queryAt bad priced cost x y n den bonus : Nat} {site : ServiceReserve.Site}

theorem widths {a d : Nat} (ok : proportion x y n den bonus = some (a,d)) :
    a < modulus ∧ d < modulus := by
  unfold proportion at ok
  split at ok
  next safe =>
    cases ok
    exact ⟨safe.2.2.2.2,Nat.lt_of_le_of_lt (Nat.div_le_self _ _) safe.2.2.2.1⟩
  contradiction

/-- Results at intermediate cut points. Binding a single table across
    successive stages permits substitution without exposing the interpreter. -/
abbrev Replies := State → Process → Option Outcome

/-- Exact failure cost for either quotient. On success k receives the priced stack. -/
def Priced (b : Process) (cost bad priced shares : Nat) (result : Option (Nat × Nat))
    (k : Process → Nat → Nat → Prop) (reply : Replies := eval) : Prop :=
  let charge := cost + fee bad result
  match result with
  | none => ∀ j, reply j b = Gate.rejected j b (charge + 5)
  | some (a,d) =>
    let q := next b charge ⟨priced,[a,d,shares],b.cpu.memory⟩ b.journal
    (∀ j, reply j b = Market.Exact.low j b charge (reply j q)) ∧ k q a d

theorem Priced.map {shares : Nat} {result : Option (Nat × Nat)} {reply : Replies}
    {k l : Process → Nat → Nat → Prop}
    (h : Priced b cost bad priced shares result k reply)
    (step : ∀ q x y, k q x y → l q x y) :
    Priced b cost bad priced shares result l reply := by
  cases result with
  | none => exact h
  | some pair =>
    obtain ⟨x,y⟩ := pair
    exact ⟨h.1,step _ x y h.2⟩

theorem proceed {reserve : Nat} {k : Process → Nat → Nat → Prop}
    (ans : Answer code p token queryAt site (supply st) [] b reserve)
    (reject : Gate.Deny code bad)
    (rep : Exchange.Represents live (project p.journal p.env.owner) st)
    (path : ServiceProportion.quoted code (snapshot p)
      ⟨site.reserve,[supply st],b.cpu.memory⟩ cost bad priced b.cpu.memory (supply st) x y n den bonus)
    (resume : ∀ q a d, image q = code → q.cpu = ⟨priced,[a,d,supply st],q.cpu.memory⟩ →
      q.cpu.memory.length = 64 → q.env.readOnly = false →
      (project q.journal q.env.owner).current 0 = token.val →
      Exchange.Represents live (project q.journal q.env.owner) st →
      Pure.input q.env = Pure.input p.env → q.env.sender = p.env.sender →
      a < modulus → d < modulus → k q a d) :
    Priced b cost bad priced (supply st) (proportion x y n den bonus) k := by
  obtain ⟨a,_,_,_,back⟩ := ans.receipt
  have stack : b.cpu = ⟨site.reserve,[supply st],b.cpu.memory⟩ := by
    rw [←back.pc,←back.stack]
  have path := path b ans.img ans.snap stack
  unfold Priced
  dsimp only
  cases result : proportion x y n den bonus with
  | none =>
    rw [result] at path
    intro j
    refine Gate.Deny.linear (d:=bad) ?_ path rfl (by simp [Exchange.Proportion.values]) j
    exact ans.img.symm ▸ reject
  | some pair =>
    obtain ⟨a,d⟩ := pair
    rw [result] at path
    obtain ⟨wa,wd⟩ := widths result
    refine ⟨fun j => Market.Exact.adv path rfl,?_⟩
    exact resume _ a d ans.img rfl ans.size ans.rw ans.slot (rep.same back.storage)
      back.input (congrArg (fun env => env.sender) ans.frame) wa wd

/-- The state is provisional. The continuation determines commit or rollback. -/
def Provisional (code : Bytes) (p : Process) (frame : EVM.Frame) (t : Storage.State)
    (live : LP.Scope) (post : DSL.State) (k : State → Process → Option Outcome)
    (reply : Replies := eval) (cap : Option Nat := none) : Prop :=
  Exchange.Represents live t post ∧ DSL.Exchange.Valid post ∧ DSL.Exchange.contract.invariant post ∧
    ∃ spent need, Liquidity.Replay.Capped cap need (Storage.Path code (Pure.input p.env) (World.Execution.context p.journal p.env)
      p.cpu (project p.journal p.env.owner) spent need frame t) ∧
      ∀ j, reply j p = Market.Exact.low j p need (k j (applyStorage p spent frame t))

theorem Provisional.forget {frame t live post k reply cap}
    (h : Provisional code p frame t live post k reply cap) :
    Provisional code p frame t live post k reply := by
  obtain ⟨rep,v,inv,spent,need,path,exec⟩ := h
  exact ⟨rep,v,inv,spent,need,path.forget,exec⟩

theorem commit {cap : Option Nat} {start frame : EVM.Frame} {t : Storage.State} {post : DSL.State}
    {k : State → Process → Option Outcome} {ok : Prop}
    (settle : Liquidity.Replay.Settlement code (Pure.input p.env)
      (World.Execution.context p.journal p.env) start (project p.journal p.env.owner)
      bad ok frame t live post cap)
    (img : image p = code) (cpu : p.cpu = start) (pass : ok)
    (resume : ∀ spent j, eval j (applyStorage p spent frame t) = k j (applyStorage p spent frame t)) :
    Provisional code p frame t live post k (cap:=cap) := by
  obtain ⟨⟨spent,need,path⟩,rep,v,inv⟩ := settle.1 pass
  rw [←cpu] at path
  refine ⟨rep,v,inv,spent,need,path,?_⟩
  have path := path.forget
  rw [←img] at path
  intro j
  unfold Market.Exact.low
  split
  · exact storage_short (p:=p) path (by assumption) j
  next enough =>
    exact (eval_storage (p:=p) path (Nat.le_of_not_lt enough) j).trans (resume spent j)

end FormalEVM.IR.Auto.ServiceLPSettlement

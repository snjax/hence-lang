import FormalEVM.IR.Auto.ServiceLPSettlement
import FormalEVM.IR.Auto.ServiceReceipt

/-! Compose the proportional issue branch with arbitrary source limits and
    relocatable receipt code. Both token calls use actual World outcomes. -/
namespace FormalEVM.IR.Auto.ServiceMoreIssue
open EVM World.Execution
open World hiding Bytes
open Market ServiceQuoteResult
open Market.Liquidity (credit credit_resize)
open Market.Liquidity.Replay (Bound Guards Addition wraps)
open DSL.LP (supply balance mint)
open DSL.Exchange.Full.Liquidity (proportion)
set_option maxRecDepth 12000
set_option maxHeartbeats 300000

variable {raw : List Nat} {code : Bytes} {gs : List Bound}
  {queryAt bad priced collect issued perform gas : Nat}
  {deposit withdraw : ServiceReserve.Site} {withdrawn removed done reply : Nat}
  {p b : Process} {token : Address} {live : LP.Scope} {st : DSL.State}
  {n x y : Nat}

def quote (d : Snapshot) (shares reserve : Nat) :=
  proportion reserve shares d.input.value (d.balance - d.input.value) 1

theorem widths {d : Snapshot} {shares : Nat} (ok : quote d shares n = some (x,y)) :
    x < modulus ∧ y < modulus := ServiceLPSettlement.widths ok

/-- The credit is the provisional state before transferFrom. The path
    witnesses distinguish gas spent from the minimum needed at SSTORE.
    Committing this state still depends on the payment and the final logs. -/
def Payment (raw : List Nat) (code : Bytes) (collect issued perform gas : Nat)
    (token : Address) (live : LP.Scope) (st : DSL.State) (q : Process)
    (x y : Nat) (reply : ServiceLPSettlement.Replies := eval) (cap : Option Nat := none) : Prop :=
  let e := World.Execution.context q.journal q.env
  let s := project q.journal q.env.owner
  let t := credit s e (supply st+y) (balance st e.caller+y)
  let post := mint st e.caller y
  let frame : EVM.Frame := ⟨collect,[x,issued,x,y,supply st],q.cpu.memory⟩
  ServiceLPSettlement.Provisional code q frame t live post (fun j ready =>
    ServiceCharge.outcome j ready perform gas issued x token [x,y,supply st]
      (ServiceLiquidityLogs.issueResult raw DSL.Exchange.Full.imports code issued x y j)) reply cap

theorem Payment.forget {q replies cap}
    (h : Payment raw code collect issued perform gas token live st q x y replies cap) :
    Payment raw code collect issued perform gas token live st q x y replies := by
  dsimp only [Payment] at h ⊢
  exact ServiceLPSettlement.Provisional.forget h

private theorem pay {cap : Option Nat}
    (settle : Addition code gs priced collect issued bad cap)
    (charge : ServiceCharge.Certificate code bad collect perform gas)
    (logs : ServiceLiquidityLogs.Certificate raw DSL.Exchange.Full.imports code issued removed done reply)
    (img : image p = code) (cpu : p.cpu = ⟨priced,[x,y,supply st],p.cpu.memory⟩)
    (space : p.cpu.memory.length = 64) (rw : p.env.readOnly = false)
    (slot : (project p.journal p.env.owner).current 0 = token.val)
    (rep : Exchange.Represents live (project p.journal p.env.owner) st)
    (valid : DSL.Exchange.Valid st) (wx : x < modulus) (wy : y < modulus)
    (ok : gs.all (·.holds (Pure.input p.env) x y) = true ∧ supply st + y < modulus) :
    Payment raw code collect issued perform gas token live st p x y (cap:=cap) := by
  let e := World.Execution.context p.journal p.env
  let s := project p.journal p.env.owner
  let t := credit s e (supply st+y) (balance st e.caller+y)
  let f : EVM.Frame := ⟨collect,[x,issued,x,y,supply st],p.cpu.memory⟩
  unfold Payment
  dsimp only
  refine ServiceLPSettlement.commit
    (settle _ e s x y p.cpu.memory live st rw p.env.sender.isLt rep valid wy) img cpu ok ?_
  intro cost j
  refine ServiceReceipt.issue (p:=applyStorage p cost f t) (tail:=[supply st])
    charge logs img rfl space wx ?_ (by simp) rw j
  change (project (patch p.journal p.env.owner t) p.env.owner).current 0 = _
  rw [project_patch]
  exact ((credit_resize s e _ _).frame 0 (by decide) (by unfold LP.units; omega)).trans slot

/-- Reuse the two generated slices also on failure. The weaker rejection
    clause of Replay.Settlement deliberately hides the final stack length. -/
def Fits (code : Bytes) (start stop bad cost : Nat) : Prop :=
  ∀ (i : Input) (e : Storage.Env) (s : Storage.State) (x y z : Nat) (m : Bytes),
    Storage.Plain code i e ⟨start,[x,y,z],m⟩ s cost
      ⟨if z > ((y+z)%modulus) then bad else stop,[(y+z)%modulus,x,y,z],m⟩ s

variable {test write guardCost testCost : Nat}

private theorem deny
    (guards : Guards code gs priced test bad guardCost) (fits : Fits code test write bad testCost)
    (reject : Gate.Deny code bad) (img : image p = code)
    {z : Nat} (cpu : p.cpu = ⟨priced,[x,y,z],p.cpu.memory⟩)
    (wz : z < modulus) (wy : y < modulus)
    (fail : ¬(gs.all (·.holds (Pure.input p.env) x y) = true ∧ z+y < modulus)) :
    ∀ j, eval j p = Gate.rejected j p
      ((if gs.all (·.holds (Pure.input p.env) x y) then guardCost+testCost else guardCost)+5) := by
  subst code
  let e := World.Execution.context p.journal p.env
  let s := project p.journal p.env.owner
  have start := guards (Pure.input p.env) e s x y z p.cpu.memory
  intro j
  split
  next ok =>
    rw [ite_eq_left ok] at start
    have check := fits (Pure.input p.env) e s x y z p.cpu.memory
    rw [Nat.add_comm y,ite_eq_left (wraps wz wy (fun w => fail ⟨ok,w⟩))] at check
    have path := Gate.Linear.storage (p:=p) (cpu.symm ▸ Storage.join start check)
    refine Gate.Deny.linear (d:=bad) ?_ path rfl (by simp) j
    exact reject
  next no =>
    rw [ite_eq_right no] at start
    have path := Gate.Linear.storage (p:=p) (cpu.symm ▸ start)
    refine Gate.Deny.linear (d:=bad) ?_ path rfl (by simp) j
    exact reject

/-- Exact outcome after a decoded reserve reply. A failed division,
    failed source limit and overflowing supply have distinct gas costs. -/
def Result (raw : List Nat) (code : Bytes) (gs : List Bound)
    (bad priced collect issued perform gas guardCost testCost : Nat)
    (token : Address) (live : LP.Scope) (st : DSL.State) (p b : Process) (n : Nat)
    (reply : ServiceLPSettlement.Replies := eval) (cap : Option Nat := none) : Prop :=
  ServiceLPSettlement.Priced b 60 bad priced (supply st) (quote (snapshot p) (supply st) n) (fun q x y =>
    let pass := gs.all (·.holds (Pure.input p.env) x y)
    if pass = true ∧ supply st + y < modulus then
      Payment raw code collect issued perform gas token live st q x y reply cap
    else ∀ j, reply j q = Gate.rejected j q ((if pass then guardCost+testCost else guardCost)+5)) reply

theorem Result.forget {b n replies cap}
    (h : Result raw code gs bad priced collect issued perform gas guardCost testCost
      token live st p b n replies cap) :
    Result raw code gs bad priced collect issued perform gas guardCost testCost
      token live st p b n replies := by
  unfold Result at h ⊢
  refine ServiceLPSettlement.Priced.map h ?_
  intro q x y paid
  dsimp only at paid ⊢
  split at paid
  next ok => rw [ite_eq_left ok]; exact Payment.forget paid
  next bad => rw [ite_eq_right bad]; exact paid

/-- Reuse the general reserve call with a continuation for *every* real
    decoded answer. No compliance or availability of the token is assumed. -/
def ExecutionAt (raw : List Nat) (code : Bytes) (gs : List Bound) (queryAt bad : Nat)
    (deposit : ServiceReserve.Site) (priced collect issued perform gas : Nat)
    (guardCost testCost : Nat) (cap : Option Nat := none) : Prop :=
  ∀ (p : Process) (token : Address) (live : LP.Scope) (st : DSL.State),
    image p = code → p.cpu = ⟨deposit.acquire,[supply st],[]⟩ →
    (project p.journal p.env.owner).current 0 = token.val →
    Exchange.Represents live (project p.journal p.env.owner) st → DSL.Exchange.Valid st →
    (snapshot p).balance < modulus → (snapshot p).input.value ≤ (snapshot p).balance →
    (∀ j k, (∀ b n, Answer code p token queryAt deposit (supply st) [] b n → eval j b = k b n) →
      eval j p = readReserve j p token queryAt deposit (supply st) [] k) ∧
    ∀ b n, Answer code p token queryAt deposit (supply st) [] b n →
      Result raw code gs bad priced collect issued perform gas guardCost testCost token live st p b n
        (cap:=cap)

def Execution (raw : List Nat) (code : Bytes) (gs : List Bound) (queryAt bad : Nat)
    (deposit : ServiceReserve.Site) (priced collect issued perform gas : Nat) : Prop :=
  ∃ guardCost testCost, ExecutionAt raw code gs queryAt bad
    deposit priced collect issued perform gas guardCost testCost

theorem ExecutionAt.forget {cap : Option Nat}
    (h : ExecutionAt raw code gs queryAt bad
      deposit priced collect issued perform gas guardCost testCost cap) :
    Execution raw code gs queryAt bad deposit priced collect issued perform gas := by
  refine ⟨guardCost,testCost,?_⟩
  intro p token live st img cpu slot rep valid bound paid
  obtain ⟨run,finish⟩ := h p token live st img cpu slot rep valid bound paid
  exact ⟨run,fun b n ans => (finish b n ans).forget⟩

theorem certifyAt {cap : Option Nat}
    (prices : ServiceProportion.Certificate code queryAt bad deposit withdraw priced withdrawn)
    (settle : Addition code gs priced collect issued bad cap)
    (guards : Guards code gs priced test bad guardCost) (fits : Fits code test write bad testCost)
    (charge : ServiceCharge.Certificate code bad collect perform gas)
    (logs : ServiceLiquidityLogs.Certificate raw DSL.Exchange.Full.imports code issued removed done reply) :
    ExecutionAt raw code gs queryAt bad
      deposit priced collect issued perform gas guardCost testCost cap := by
  intro p token live st img cpu slot rep valid bound paid
  refine ⟨prices.addQuery.withContinuation img cpu slot (by simp),?_⟩
  intro b n ans
  have path := prices.add (snapshot p) b.cpu.memory (supply st)
    (by rw [ans.size]; decide) bound valid.lp.fits paid
  rw [ans.word] at path
  unfold Result quote
  refine ServiceLPSettlement.proceed ans prices.addQuery.gate.deny rep path ?_
  intro q x y imageQ stack space rw slotQ post input _ wx wy
  rw [←input]
  dsimp only
  split
  · exact pay (p:=q) settle charge logs imageQ stack space rw slotQ post valid wx wy (by assumption)
  · exact deny (p:=q) (x:=x) (y:=y) guards fits prices.addQuery.gate.deny imageQ stack
      valid.lp.fits wy (by assumption)

theorem certify
    (prices : ServiceProportion.Certificate code queryAt bad deposit withdraw priced withdrawn)
    (settle : Addition code gs priced collect issued bad)
    (guards : Guards code gs priced test bad guardCost) (fits : Fits code test write bad testCost)
    (charge : ServiceCharge.Certificate code bad collect perform gas)
    (logs : ServiceLiquidityLogs.Certificate raw DSL.Exchange.Full.imports code issued removed done reply) :
    Execution raw code gs queryAt bad deposit priced collect issued perform gas :=
  (certifyAt prices settle guards fits charge logs).forget

end FormalEVM.IR.Auto.ServiceMoreIssue

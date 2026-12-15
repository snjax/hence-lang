import FormalEVM.IR.Auto.ServiceQuoteResult
import FormalEVM.IR.Auto.ServiceProportion
import FormalEVM.IR.Auto.ServiceReceipt
import FormalEVM.Market.Liquidity.Replay
import FormalEVM.World.GatedStorage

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
open Exchange.Proportion (fee)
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
    x < modulus ∧ y < modulus := by
  unfold quote proportion at ok
  split at ok
  next safe =>
    cases ok
    exact ⟨safe.2.2.2.2,Nat.lt_of_le_of_lt (Nat.div_le_self _ _) safe.2.2.2.1⟩
  contradiction

/-- The credit is the provisional state before transferFrom. The path
    witnesses distinguish gas spent from the minimum needed at SSTORE.
    Committing this state still depends on the payment and the final logs. -/
def Payment (raw : List Nat) (code : Bytes) (collect issued perform gas : Nat)
    (token : Address) (live : LP.Scope) (st : DSL.State) (q : Process)
    (x y : Nat) : Prop :=
  let e := World.Execution.context q.journal q.env
  let s := project q.journal q.env.owner
  let t := credit s e (supply st+y) (balance st e.caller+y)
  let post := mint st e.caller y
  let frame : EVM.Frame := ⟨collect,[x,issued,x,y,supply st],q.cpu.memory⟩
  Exchange.Represents live t post ∧ DSL.Exchange.Valid post ∧ DSL.Exchange.contract.invariant post ∧
    ∃ spent need, Storage.Path code (Pure.input q.env) e q.cpu s spent need frame t ∧
      ∀ j, eval j q = Market.Exact.low j q need
        (ServiceCharge.outcome j (applyStorage q spent frame t) perform gas issued x token
          [x,y,supply st] (ServiceLiquidityLogs.issueResult raw DSL.Exchange.Full.imports
            code issued x y j))

private theorem pay
    (settle : Addition code gs priced collect issued bad)
    (charge : ServiceCharge.Certificate code bad collect perform gas)
    (logs : ServiceLiquidityLogs.Certificate raw DSL.Exchange.Full.imports code issued removed done reply)
    (img : image p = code) (cpu : p.cpu = ⟨priced,[x,y,supply st],p.cpu.memory⟩)
    (space : p.cpu.memory.length = 64) (rw : p.env.readOnly = false)
    (slot : (project p.journal p.env.owner).current 0 = token.val)
    (rep : Exchange.Represents live (project p.journal p.env.owner) st)
    (valid : DSL.Exchange.Valid st) (wx : x < modulus) (wy : y < modulus)
    (ok : gs.all (·.holds (Pure.input p.env) x y) = true ∧ supply st + y < modulus) :
    Payment raw code collect issued perform gas token live st p x y := by
  let e := World.Execution.context p.journal p.env
  let s := project p.journal p.env.owner
  let t := credit s e (supply st+y) (balance st e.caller+y)
  let f : EVM.Frame := ⟨collect,[x,issued,x,y,supply st],p.cpu.memory⟩
  obtain ⟨⟨cost,need,path⟩,post,v,inv⟩ :=
    (settle _ e s x y p.cpu.memory live st rw p.env.sender.isLt rep valid wy).1 ok
  have writes : Storage.Path code (Pure.input p.env) e p.cpu s cost need f t := by
    exact cpu.symm ▸ path
  refine ⟨post,v,inv,cost,need,writes,?_⟩
  rw [←img] at writes
  intro j
  unfold Market.Exact.low
  split
  · exact storage_short (p:=p) writes (by assumption) j
  next enough =>
    refine (eval_storage (p:=p) writes (Nat.le_of_not_lt enough) j).trans ?_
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
    (token : Address) (live : LP.Scope) (st : DSL.State) (p b : Process) (n : Nat) : Prop :=
  let result := quote (snapshot p) (supply st) n
  let cost := 60 + fee bad result
  match result with
  | none => ∀ j, eval j b = Gate.rejected j b (cost + 5)
  | some (x,y) =>
    let q := next b cost ⟨priced,[x,y,supply st],b.cpu.memory⟩ b.journal
    let pass := gs.all (·.holds (Pure.input p.env) x y)
    (∀ j, eval j b = Market.Exact.low j b cost (eval j q)) ∧
    if pass = true ∧ supply st + y < modulus then
      Payment raw code collect issued perform gas token live st q x y
    else ∀ j, eval j q = Gate.rejected j q ((if pass then guardCost+testCost else guardCost)+5)

/-- Reuse the general reserve call with a continuation for *every* real
    decoded answer. No compliance or availability of the token is assumed. -/
def Execution (raw : List Nat) (code : Bytes) (gs : List Bound) (queryAt bad : Nat)
    (deposit : ServiceReserve.Site) (priced collect issued perform gas : Nat) : Prop :=
  ∃ guardCost testCost, ∀ (p : Process) (token : Address) (live : LP.Scope) (st : DSL.State),
    image p = code → p.cpu = ⟨deposit.acquire,[supply st],[]⟩ →
    (project p.journal p.env.owner).current 0 = token.val →
    Exchange.Represents live (project p.journal p.env.owner) st → DSL.Exchange.Valid st →
    (snapshot p).balance < modulus → (snapshot p).input.value ≤ (snapshot p).balance →
    (∀ j k, (∀ b n, Answer code p token queryAt deposit (supply st) [] b n → eval j b = k b n) →
      eval j p = readReserve j p token queryAt deposit (supply st) [] k) ∧
    ∀ b n, Answer code p token queryAt deposit (supply st) [] b n →
      Result raw code gs bad priced collect issued perform gas guardCost testCost token live st p b n

theorem certify
    (prices : ServiceProportion.Certificate code queryAt bad deposit withdraw priced withdrawn)
    (settle : Addition code gs priced collect issued bad)
    (guards : Guards code gs priced test bad guardCost) (fits : Fits code test write bad testCost)
    (charge : ServiceCharge.Certificate code bad collect perform gas)
    (logs : ServiceLiquidityLogs.Certificate raw DSL.Exchange.Full.imports code issued removed done reply) :
    Execution raw code gs queryAt bad deposit priced collect issued perform gas := by
  refine ⟨guardCost,testCost,?_⟩
  intro p token live st img cpu slot rep valid bound paid
  refine ⟨prices.addQuery.withContinuation img cpu slot (by simp),?_⟩
  intro b n ans
  obtain ⟨a,_,_,_,back⟩ := ans.receipt
  have stack : b.cpu = ⟨deposit.reserve,[supply st],b.cpu.memory⟩ := by
    rw [←back.pc,←back.stack]
  have path := prices.add (snapshot p) b.cpu.memory (supply st)
    (by rw [ans.size]; decide) bound valid.lp.fits paid
  have path := path b ans.img ans.snap stack
  rw [ans.word] at path
  rw [show proportion n (supply st) (snapshot p).input.value
    ((snapshot p).balance-(snapshot p).input.value) 1 = quote (snapshot p) (supply st) n from rfl] at path
  unfold Result
  dsimp only
  cases result : quote (snapshot p) (supply st) n with
  | none =>
    rw [result] at path
    intro j
    refine Gate.Deny.linear (d:=bad) ?_ path rfl (by simp [Exchange.Proportion.values]) j
    exact ans.img.symm ▸ prices.addQuery.gate.deny
  | some pair =>
    obtain ⟨x,y⟩ := pair
    rw [result] at path
    have input : Pure.input b.env = Pure.input p.env := back.input
    have post : Exchange.Represents live (project b.journal b.env.owner) st :=
      rep.same back.storage
    obtain ⟨wx,wy⟩ := widths result
    let q := next b (60 + fee bad (some (x,y))) ⟨priced,[x,y,supply st],b.cpu.memory⟩ b.journal
    refine ⟨fun j => Market.Exact.adv path rfl,?_⟩
    rw [←input]
    split
    · exact pay (p:=q) settle charge logs ans.img rfl ans.size ans.rw ans.slot post valid wx wy
        (by assumption)
    · exact deny (p:=q) (x:=x) (y:=y) guards fits prices.addQuery.gate.deny ans.img rfl
        valid.lp.fits wy (by assumption)

end FormalEVM.IR.Auto.ServiceMoreIssue

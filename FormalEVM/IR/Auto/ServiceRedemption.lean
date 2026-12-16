import FormalEVM.IR.Auto.ServiceLPSettlement
import FormalEVM.IR.Auto.ServiceLiquidityPay

/-! Compose the checked reserve query, two quotients, source limits, owner
    lookup and provisional burn with the two actual payment continuations. -/
namespace FormalEVM.IR.Auto.ServiceRedemption
open EVM World.Execution
open World hiding Bytes
open Market ServiceQuoteResult
open Market.Liquidity (debit debit_resize)
open Market.Liquidity.Replay (Bound Guards Removal)
open Token (arg)
open DSL.LP (supply balance burn)
open DSL.Exchange.Full.Liquidity (proportion)
set_option maxRecDepth 12000
set_option maxHeartbeats 300000

variable {raw : List Nat} {code : Bytes} {gs : List Bound}
  {queryAt bad priced refund payout perform gas : Nat}
  {deposit withdraw : ServiceReserve.Site} {added issued removed done reply : Nat}
  {p : Process} {token : Address} {live : LP.Scope} {st : DSL.State}
  {x y : Nat}

def quote (d : Snapshot) (shares reserve : Nat) :=
  proportion d.balance reserve (read 32 (d.input.data.drop 4)) shares 0

/-- Burning shares is provisional until both sends and the log/return path complete. -/
def Payment (raw : List Nat) (code : Bytes) (refund perform gas removed : Nat)
    (token : Address) (live : LP.Scope) (st : DSL.State) (q : Process)
    (x y : Nat) (reply : ServiceLPSettlement.Replies := eval) (cap : Option Nat := none) : Prop :=
  let e := World.Execution.context q.journal q.env
  let s := (project q.journal q.env.owner).touch (LP.units e.caller)
  let amount := arg (Pure.input q.env) 4
  let t := debit s e (supply st-amount) (balance st e.caller-amount)
  let post := burn st e.caller amount
  let frame : EVM.Frame := ⟨refund,[0,e.caller,x,0,0,0,0,x,y,supply st],q.cpu.memory⟩
  ServiceLPSettlement.Provisional code q frame t live post (fun j ready =>
    ServicePayEth.sendThen j ready ready.env.sender x [x,y,supply st]
      (ServiceLiquidityPay.payToken raw DSL.Exchange.Full.imports code perform gas removed
        x y [supply st] j token)) reply cap

theorem Payment.forget {q replies cap}
    (h : Payment raw code refund perform gas removed token live st q x y replies cap) :
    Payment raw code refund perform gas removed token live st q x y replies := by
  dsimp only [Payment] at h ⊢
  exact ServiceLPSettlement.Provisional.forget h

private theorem pay {cap : Option Nat}
    (settle : Removal code gs priced refund bad cap)
    (receipts : ServiceLiquidityPay.Certificate raw DSL.Exchange.Full.imports code bad
      perform gas refund payout issued removed done reply)
    (img : image p = code) (cpu : p.cpu = ⟨priced,[x,y,supply st],p.cpu.memory⟩)
    (space : p.cpu.memory.length = 64) (rw : p.env.readOnly = false)
    (slot : (project p.journal p.env.owner).current 0 = token.val)
    (rep : Exchange.Represents live (project p.journal p.env.owner) st)
    (valid : DSL.Exchange.Valid st) (wy : y < modulus)
    (ok : gs.all (·.holds (Pure.input p.env) x y) = true ∧
      arg (Pure.input p.env) 4 ≤ balance st p.env.sender.val) :
    Payment raw code refund perform gas removed token live st p x y (cap:=cap) := by
  let e := World.Execution.context p.journal p.env
  let s := project p.journal p.env.owner
  let amount := arg (Pure.input p.env) 4
  let t := debit (s.touch (LP.units e.caller)) e (supply st-amount) (balance st e.caller-amount)
  let f : EVM.Frame := ⟨refund,[0,e.caller,x,0,0,0,0,x,y,supply st],p.cpu.memory⟩
  unfold Payment
  dsimp only
  refine ServiceLPSettlement.commit
    (settle _ e s x y p.cpu.memory live st rw p.env.sender.isLt rep valid) img cpu ok ?_
  intro cost j
  refine receipts.run (p:=applyStorage p cost f t) (xs:=[supply st]) img rfl space (by simp) wy ?_ rw j
  change (project (patch p.journal p.env.owner t) p.env.owner).current 0 = _
  rw [project_patch]
  exact ((debit_resize (s.touch (LP.units e.caller)) e _ _).frame 0 (by decide)
    (by unfold LP.units; omega)).trans slot

/-- The generated slices either side of the dynamic owner SLOAD. -/
def Owner (code : Bytes) (start lookup price : Nat) : Prop :=
  ∀ (i : Input) (e : Storage.Env) (s : Storage.State) (x y z : Nat) (m : Bytes),
    Storage.Plain code i e ⟨start,[x,y,z],m⟩ s price
      ⟨lookup,[(2 + e.caller) % modulus,(2 + e.caller) % modulus,x,y,z],m⟩ s

def Funds (code : Bytes) (start stop bad price : Nat) : Prop :=
  ∀ (i : Input) (e : Storage.Env) (s : Storage.State) (funds key x y z : Nat) (m : Bytes),
    Storage.Plain code i e ⟨start,[funds,key,x,y,z],m⟩ s price
      ⟨if funds < read 32 (i.data.drop 4) then bad else stop,[funds,key,x,y,z],m⟩ s

def testCost (p : Process) (pre post : Nat) :=
  pre + Storage.sloadCost ((project p.journal p.env.owner).warm (LP.units p.env.sender.val)) + post

variable {test lookup write guardCost ownerCost fundsCost : Nat}

private theorem deny
    (guards : Guards code gs priced test bad guardCost)
    (owner : Owner code test lookup ownerCost)
    (funds : Funds code (lookup+1) write bad fundsCost)
    (op : (code[lookup]?.getD 0).toNat = 0x54) (reject : Gate.Deny code bad)
    (img : image p = code) (cpu : p.cpu = ⟨priced,[x,y,supply st],p.cpu.memory⟩)
    (rep : Exchange.Represents live (project p.journal p.env.owner) st)
    (fail : ¬(gs.all (·.holds (Pure.input p.env) x y) = true ∧
      arg (Pure.input p.env) 4 ≤ balance st p.env.sender.val)) :
    ∀ j, eval j p = Gate.rejected j p
      ((if gs.all (·.holds (Pure.input p.env) x y)
        then guardCost+testCost p ownerCost fundsCost else guardCost)+5) := by
  subst code
  let i := Pure.input p.env
  let e := World.Execution.context p.journal p.env
  let s := project p.journal p.env.owner
  let z := supply st
  have start := guards i e s x y z p.cpu.memory
  intro j
  split
  next ok =>
    rw [ite_eq_left ok] at start
    let key := LP.units e.caller
    have addr : e.caller < 2^160 := p.env.sender.isLt
    have keyAt := owner i e s x y z p.cpu.memory
    rw [LP.unitKey addr] at keyAt
    have get := Storage.join keyAt (Region.load op (by simp))
    have check := Storage.join get (funds i e (s.touch key) (s.current key) key x y z p.cpu.memory)
    have short : balance st e.caller < arg i 4 := Nat.lt_of_not_ge (fun h => fail ⟨ok,h⟩)
    unfold arg at short
    have readSlot : s.current key = balance st e.caller := rep.lp.funds e.caller addr
    rw [readSlot,ite_eq_left short] at check
    have path := Gate.Linear.storage (p:=p) (cpu.symm ▸ Storage.join start check)
    refine Gate.Deny.linear (d:=bad) ?_ path rfl (by simp) j
    exact reject
  next no =>
    rw [ite_eq_right no] at start
    have path := Gate.Linear.storage (p:=p) (cpu.symm ▸ start)
    refine Gate.Deny.linear (d:=bad) ?_ path rfl (by simp) j
    exact reject

def Result (raw : List Nat) (code : Bytes) (gs : List Bound)
    (bad priced refund perform gas removed guardCost ownerCost fundsCost : Nat)
    (token : Address) (live : LP.Scope) (st : DSL.State) (p b : Process) (n : Nat)
    (reply : ServiceLPSettlement.Replies := eval) (cap : Option Nat := none) : Prop :=
  ServiceLPSettlement.Priced b 36 bad priced (supply st) (quote (snapshot p) (supply st) n) (fun q x y =>
    let pass := gs.all (·.holds (Pure.input p.env) x y)
    if pass = true ∧ arg (Pure.input p.env) 4 ≤ balance st p.env.sender.val then
      Payment raw code refund perform gas removed token live st q x y reply cap
    else ∀ j, reply j q = Gate.rejected j q
      ((if pass then guardCost+testCost q ownerCost fundsCost else guardCost)+5)) reply

attribute [local irreducible] quote in
theorem Result.forget {b n replies cap}
    (h : Result raw code gs bad priced refund perform gas removed guardCost ownerCost fundsCost
      token live st p b n replies cap) :
    Result raw code gs bad priced refund perform gas removed guardCost ownerCost fundsCost
      token live st p b n replies := by
  unfold Result at h ⊢
  refine ServiceLPSettlement.Priced.map h ?_
  intro q x y paid
  dsimp only at paid ⊢
  split at paid
  next ok => rw [ite_eq_left ok]; exact Payment.forget paid
  next bad => rw [ite_eq_right bad]; exact paid

/-- Start with the decoded supply. Every decoded answer is handled, without assuming
    that a child call succeeds or is even supported by the model. -/
def ExecutionAt (raw : List Nat) (code : Bytes) (gs : List Bound) (queryAt bad : Nat)
    (withdraw : ServiceReserve.Site) (priced refund perform gas removed : Nat)
    (guardCost ownerCost fundsCost : Nat) (cap : Option Nat := none) : Prop :=
  ∀ (p : Process) (token : Address) (live : LP.Scope) (st : DSL.State),
    image p = code → p.cpu = ⟨withdraw.acquire,[supply st],[]⟩ →
    (project p.journal p.env.owner).current 0 = token.val →
    Exchange.Represents live (project p.journal p.env.owner) st → DSL.Exchange.Valid st →
    (snapshot p).balance < modulus →
    (∀ j k, (∀ b n, Answer code p token queryAt withdraw (supply st) [] b n → eval j b = k b n) →
      eval j p = readReserve j p token queryAt withdraw (supply st) [] k) ∧
    ∀ b n, Answer code p token queryAt withdraw (supply st) [] b n →
      Result raw code gs bad priced refund perform gas removed guardCost ownerCost fundsCost token live st p b n
        (cap:=cap)

def Execution (raw : List Nat) (code : Bytes) (gs : List Bound) (queryAt bad : Nat)
    (withdraw : ServiceReserve.Site) (priced refund perform gas removed : Nat) : Prop :=
  ∃ guardCost ownerCost fundsCost, ExecutionAt raw code gs queryAt bad
    withdraw priced refund perform gas removed guardCost ownerCost fundsCost

attribute [local irreducible] quote in
theorem ExecutionAt.forget {cap : Option Nat}
    (h : ExecutionAt raw code gs queryAt bad
      withdraw priced refund perform gas removed guardCost ownerCost fundsCost cap) :
    Execution raw code gs queryAt bad withdraw priced refund perform gas removed := by
  refine ⟨guardCost,ownerCost,fundsCost,?_⟩
  intro p token live st img cpu slot rep valid bound
  obtain ⟨run,finish⟩ := h p token live st img cpu slot rep valid bound
  exact ⟨run,fun b n ans => (finish b n ans).forget⟩

theorem certifyAt {cap : Option Nat}
    (prices : ServiceProportion.Certificate code queryAt bad deposit withdraw added priced)
    (settle : Removal code gs priced refund bad cap)
    (guards : Guards code gs priced test bad guardCost)
    (owner : Owner code test lookup ownerCost)
    (funds : Funds code (lookup+1) write bad fundsCost)
    (op : (code[lookup]?.getD 0).toNat = 0x54)
    (receipts : ServiceLiquidityPay.Certificate raw DSL.Exchange.Full.imports code bad
      perform gas refund payout issued removed done reply) :
    ExecutionAt raw code gs queryAt bad
      withdraw priced refund perform gas removed guardCost ownerCost fundsCost cap := by
  intro p token live st img cpu slot rep valid bound
  refine ⟨prices.removeQuery.withContinuation img cpu slot (by simp),?_⟩
  intro b n ans
  have path := prices.remove (snapshot p) b.cpu.memory (supply st)
    (by rw [ans.size]; decide) bound valid.lp.fits
  rw [ans.word] at path
  unfold Result quote
  -- Keep calldata words opaque while joining the quote to its continuation.
  generalize read 32 ((snapshot p).input.data.drop 4) = amount at path ⊢
  refine ServiceLPSettlement.proceed ans prices.removeQuery.gate.deny rep path ?_
  intro q x y imageQ stack space rw slotQ post input sender _ wy
  rw [←input,←sender]
  dsimp only
  split
  · exact pay (p:=q) settle receipts imageQ stack space rw slotQ post valid wy (by assumption)
  · exact deny (p:=q) (x:=x) (y:=y) guards owner funds op prices.removeQuery.gate.deny imageQ stack
      post (by assumption)

theorem certify
    (prices : ServiceProportion.Certificate code queryAt bad deposit withdraw added priced)
    (settle : Removal code gs priced refund bad)
    (guards : Guards code gs priced test bad guardCost)
    (owner : Owner code test lookup ownerCost)
    (funds : Funds code (lookup+1) write bad fundsCost)
    (op : (code[lookup]?.getD 0).toNat = 0x54)
    (receipts : ServiceLiquidityPay.Certificate raw DSL.Exchange.Full.imports code bad
      perform gas refund payout issued removed done reply) :
    Execution raw code gs queryAt bad withdraw priced refund perform gas removed :=
  (certifyAt prices settle guards owner funds op receipts).forget

end FormalEVM.IR.Auto.ServiceRedemption

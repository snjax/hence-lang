import TokenCall
import FormalEVM.V1.Packet
import FormalEVM.V1.Code

/-! The four GAS → CALL boundaries of the literal V1 runtime. The precondition
    describes the stack and memory at GAS, not reachability from pool entry. -/
namespace FormalEVM.Bridge.ERC20.Pool
open Ethereum (UInt256 State AccountAddress)
open FormalEVM.EVM
open Slots.Message
open Slots.Token.Runtime (rt)
open FormalEVM.Token
open FormalEVM.V1 (Packet)

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

/-- The seed collects both tokens, while each trade collects one and
    sends the other. The index is the position of the GAS instruction. -/
inductive Route : Nat → Bool → AccountAddress → AccountAddress → Prop where
  | seedA : Route 332 true 30 40
  | seedB : Route 372 true 40 30
  | pullX : Route 631 true 30 40
  | pullY : Route 631 true 40 30
  | sendX : Route 671 false 30 40
  | sendY : Route 671 false 40 30

def site (p : Packet) (coin : AccountAddress) (tail : List UInt256) : Site :=
  ⟨.ofNat coin.val,⟨28⟩,.ofNat p.size,tail⟩

def atCall (s : State) := advance s 2
  ((s.machineState.gasAvailable.subNat 2).toUInt256 :: s.machineState.stack)

def child (p : Packet) (coin : AccountAddress) (tail : List UInt256) (s : State) :=
  (site p coin tail).request (atCall s) s.executionEnv.perm

def after (p : Packet) (coin : AccountAddress) (tail : List UInt256) (s : State) :=
  let c := site p coin tail
  c.resume (atCall s) (c.reply (atCall s) s.executionEnv.perm)

structure Ready (s : State) (p : Packet) (coin other : AccountAddress)
    (tail : List UInt256) : Prop where
  code : image s = V1.code
  route : Route s.machineState.pc.toNat p.collect coin other
  caller : s.executionEnv.source = p.sender
  pool : s.executionEnv.codeOwner = p.pool
  self : s.executionEnv.codeOwner = 256
  stack : s.machineState.stack = (site p coin tail).address :: ⟨0⟩ :: (site p coin tail).inputs
  height : tail.length ≤ 6
  active : s.machineState.activeWords = ⟨4⟩
  memory : s.machineState.memory.data.toList = p.memory
  amount : p.amount < modulus
  installed : Pure.Installed s.accountMap coin rt
  second : Pure.Installed s.accountMap other rt

variable {s : State} {p : Packet} {coin other : AccountAddress} {tail : List UInt256}

theorem target (p : Packet) (coin : AccountAddress) (tail : List UInt256) :
    (site p coin tail).target = coin := AccountAddress.ofUInt256_ofNat _

theorem Ready.ops (h : Ready s p coin other tail) :
    (image s)[(frame s).pc]? = some 0x5a ∧
    (image (atCall s))[(frame (atCall s)).pc]? = some 0xf1 := by
  change (image s)[s.machineState.pc.toNat]? = some 0x5a ∧
    (image s)[(s.machineState.pc + ⟨1⟩).toNat]? = some 0xf1
  rw [h.code, Word.add]
  have route := h.route
  generalize s.machineState.pc.toNat = n at route ⊢
  generalize p.collect = collect at route
  cases route <;> exact ⟨rfl,rfl⟩

theorem Ready.gasStep (h : Ready s p coin other tail) :
    refStep s = if gas s < 2 then .error .OutOfGass else .ok (atCall s, .none) := by
  have height : ¬ s.machineState.stack.length - 0 + 1 > 1024 := by
    rw [h.stack]
    simp only [site,Site.inputs,List.length_cons]
    have := h.height
    omega
  rw [refStep,Ethereum.EVM.step_gas s (by unfold Ethereum.EVM.decode; rw [lookup h.ops.1]; rfl),
    ite_eq_right height]
  rfl

theorem Ready.callStep (h : Ready s p coin other tail) :
    (site p coin tail).Checked (atCall s) s.executionEnv.perm := by
  have installed : Pure.Installed (atCall s).accountMap (site p coin tail).target rt := by
    rw [target]; exact h.installed
  apply call _ installed
  refine ⟨h.ops.2,congrArg (List.cons _) h.stack,?_,?_⟩
  · change tail.length+7 ≤ 1024; have := h.height; omega
  · change UInt256.ofNat (Ethereum.MachineState.M
      (Ethereum.MachineState.M s.machineState.activeWords.toNat 28
        (UInt256.ofNat p.size).toNat) 0 32) = s.machineState.activeWords
    rw [h.active]
    cases p with
    | mk collect => cases collect <;> simp only [Packet.size,Packet.method,Token.header,Bool.false_eq_true,↓reduceIte] <;> decide

/-- The Cancun interpreter can resume the pool with any remaining fuel.
    Depth refusal and all child outcomes are included in `after`. -/
theorem Ready.span (h : Ready s p coin other tail) (fuel : Nat) :
    reference s (fuel+2) =
      if gas s < 2 + Pure.Static.price s coin then .error .OutOfGass
      else reference (after p coin tail s) fuel := by
  have second : reference (atCall s) (fuel+1) =
      if gas s - 2 < Pure.Static.price s coin then .error .OutOfGass
      else reference (after p coin tail s) fuel := by
    have step := h.callStep.step
    have spent : gas (atCall s) = gas s - 2 := Ethereum.Sat256.subNat_toNat _ _
    have price : Pure.Static.price (atCall s) (site p coin tail).target =
        Pure.Static.price s coin := by rw [target]; rfl
    rw [Site.Step,spent,price] at step
    unfold refStep at step
    unfold reference
    rw [Ethereum.EVM.X,step]
    split <;> rfl
  have step := h.gasStep
  unfold refStep at step
  unfold reference
  rw [Ethereum.EVM.X,step]
  by_cases low : gas s < 2
  · rw [ite_eq_left low,ite_eq_left (show gas s < 2 + Pure.Static.price s coin by omega)]
    rfl
  · rw [ite_eq_right low]
    simp only [show gas s - 2 < Pure.Static.price s coin ↔
      gas s < 2 + Pure.Static.price s coin by omega] at second
    exact second

theorem Ready.wire (h : Ready s p coin other tail) :
    Pure.input ((child p coin tail s).start rt) = p.input := by
  change Input.mk (s.machineState.memory.readWithPadding 28
    (UInt256.ofNat p.size).toNat).data.toList 0 = p.input
  have small : p.size < UInt256.size := by
    cases p with
    | mk collect => cases collect <;> simp only [Packet.size,Packet.method,Token.header,Bool.false_eq_true,↓reduceIte] <;> decide
  rw [UInt256.toNat_ofNat_of_lt small,Pure.padded,h.memory]
  rfl

theorem Ready.env (h : Ready s p coin other tail) :
    (child p coin tail s).source = p.pool ∧
    (child p coin tail s).target = coin ∧
    (child p coin tail s).perm = s.executionEnv.perm ∧
    (child p coin tail s).gas.toNat = Pure.Static.grant (atCall s) coin := by
  refine ⟨(AccountAddress.ofUInt256_ofNat _).trans h.pool,target _ _ _,rfl,?_⟩
  change (UInt256.ofNat (Pure.Static.grant (atCall s) (site p coin tail).target)).toNat = _
  rw [target,UInt256.toNat_ofNat_of_lt (Pure.Static.fits _ _)]

theorem Ready.isolated (h : Ready s p coin other tail) :
    let t := after p coin tail s
    t.accountMap.get? s.executionEnv.codeOwner = s.accountMap.get? s.executionEnv.codeOwner ∧
    t.accountMap.get? other = s.accountMap.get? other ∧
    Pure.Installed t.accountMap coin rt ∧ Pure.Installed t.accountMap other rt := by
  have distinct : coin ≠ 256 ∧ coin ≠ other := by
    have route := h.route
    generalize s.machineState.pc.toNat = n at route
    generalize p.collect = collect at route
    cases route <;> decide
  have self : s.executionEnv.codeOwner ≠ (site p coin tail).target := by
    rw [h.self,target]; exact distinct.1.symm
  have next : other ≠ (site p coin tail).target := by rw [target]; exact distinct.2.symm
  have installed : Pure.Installed (atCall s).accountMap (site p coin tail).target rt := by
    rw [target]; exact h.installed
  have first := h.callStep.retains installed
  rw [target] at first
  exact ⟨h.callStep.other _ self,h.callStep.other _ next,first,h.callStep.keeps next h.second⟩

def Admitted (p : Packet) (s : State) (z : DSL.State) :=
  DSL.Examples.Token.admits (method p.method).name
    {args := p.args, sender := p.pool.val, read := z, static := !s.executionEnv.perm} []

theorem Ready.dispatch (h : Ready s p coin other tail)
    (keys : Scope) (z : DSL.State) (valid : DSL.Examples.Token.Reachable z)
    (state : Resident keys ((child p coin tail s).start rt) z)
    (layout : Covers keys p.input (Slots.env ((child p coin tail s).start rt)) p.method) :
    ∃ out next, (∀ a b, Admitted p s z a b ↔ a = out ∧ b = next) ∧
      DSL.Examples.Token.Reachable next ∧
      Delivery (child p coin tail s) keys z (method p.method).output out next := by
  have auth : Decodes p.method (Pure.input ((child p coin tail s).start rt)) := by
    rw [h.wire]; exact p.decodes h.amount
  have linked : ClassifiedMessage (child p coin tail s) keys z :=
    h.callStep.dispatch keys z valid state (by
      intro m dec
      rw [← unambiguous auth dec]
      rw [← h.wire] at layout
      exact layout)
  rcases linked with ⟨miss,_⟩|⟨m,dec,_,out,next,spec,reach,delivery⟩
  · exact False.elim (miss _ auth)
  have eq := unambiguous auth dec
  subst m
  refine ⟨out,next,?_,reach,delivery⟩
  intro a b
  specialize spec a b
  rw [Admits,h.wire,Packet.amount_args _ h.amount] at spec
  change DSL.Examples.Token.admits _
    {args := p.args, sender := (child p coin tail s).source.val, read := z,
     static := !s.executionEnv.perm} [] _ _ ↔ _ at spec
  rw [h.env.1] at spec
  exact spec

/-- Given enough gas to enter the call and free call depth, the reply of
    the token becomes the very next pool state. No condition on the gas
    required by the child is needed. -/
theorem Ready.entered (h : Ready s p coin other tail)
    (funded : 2 + Pure.Static.price s coin ≤ gas s) (depth : s.executionEnv.depth < 1024) :
    refStep s = .ok (atCall s, .none) ∧
    refStep (atCall s) = .ok ((site p coin tail).resume (atCall s)
      (child p coin tail s).send,.none) := by
  have step := h.callStep.step
  have affordable : ¬gas (atCall s) < Pure.Static.price (atCall s) (site p coin tail).target := by
    rw [target]
    change ¬(s.machineState.gasAvailable.subNat 2).toNat < Pure.Static.price s coin
    rw [Ethereum.Sat256.subNat_toNat]
    unfold gas at funded
    omega
  rw [Site.Step,ite_eq_right affordable,Site.reply,ite_eq_left
    (show (atCall s).executionEnv.depth < 1024 from depth)] at step
  exact ⟨h.gasStep.trans (ite_eq_right (by omega)),step⟩

/-- A successful DSL transfer gives the pool the canonical ABI true, or
    an empty failed reply below the token's gas threshold. -/
def Moved (q : Request) (keys : Scope) (trace : List DSL.Effect) (next : DSL.State) : Prop :=
  ∃ cost need : Nat, cost ≤ need ∧
    if q.gas.toNat < need then q.send = (q.accounts,⟨0⟩,q.journal,false,.empty)
    else ∃ t : State,
      q.send = (t.accountMap,t.machineState.gasAvailable.toUInt256,t.substate,true,
        Pure.packed (write 32 1)) ∧
      gas t = q.gas.toNat - cost ∧ Slots.Outside (q.start rt) t ∧
      Resident keys t next ∧
      Trace (Slots.env (q.start rt)) (Slots.project (q.start rt)) trace (journal t) ∧
      ∀ k : UInt256, ¬ Writable (Pure.input (q.start rt)) (Slots.env (q.start rt)) k.toNat →
        storage t k = storage (q.start rt) k

theorem moved {q : Request} {keys : Scope} {z next : DSL.State} {trace : List DSL.Effect}
    (existsOwner : Present (q.start rt))
    (receipt : Delivery q keys z .bool ⟨.success 1,trace⟩ next) : Moved q keys trace next := by
  cases receipt with
  | @commit _ _ _ data post cost need encoded logs rep keeps funded run =>
    cases encoded
    specialize run q.gas
    refine ⟨cost,need,funded,?_⟩
    dsimp only at run
    split at run
    next short => rw [ite_eq_left short]; exact run.2.2
    next enough =>
      rw [ite_eq_right enough]
      obtain ⟨t,remaining,outer,mirror,_,_,send⟩ := run
      refine ⟨t,send,remaining,outer,
        ⟨mirror.existsOwner,fun c k => (reading mirror c _).mpr (rep c k)⟩,?_,?_⟩
      · rw [journal,←mirror.logs]; exact logs
      · intro k denied
        exact (mirror.current k).symm.trans ((keeps k.toNat denied).trans
          ((Slots.projected existsOwner).current k))

theorem Ready.moves (h : Ready s p coin other tail)
    (keys : Scope) (z next : DSL.State) (trace : List DSL.Effect)
    (valid : DSL.Examples.Token.Reachable z)
    (state : Resident keys ((child p coin tail s).start rt) z)
    (layout : Covers keys p.input (Slots.env ((child p coin tail s).start rt)) p.method)
    (allowed : Admitted p s z ⟨.success 1,trace⟩ next) :
    Moved (child p coin tail s) keys trace next := by
  obtain ⟨out,t,spec,_,receipt⟩ := h.dispatch keys z valid state layout
  obtain ⟨rfl,rfl⟩ := (spec _ _).mp allowed
  have bool : (method p.method).output = .bool := by
    cases p with | mk collect => cases collect <;> rfl
  rw [bool] at receipt
  exact moved state.1 receipt

/-- Typed token errors keep their ABI bytes if the revert can be executed.
    Both low gas and forbidden static writes return an empty failure. -/
def Refused (q : Request) (reason : DSL.Failure) : Prop :=
  (reason = .staticViolation ∧ q.perm = false ∧
    q.send = (q.accounts,⟨0⟩,q.journal,false,.empty)) ∨
  ∃ data cost need, ErrorData reason data ∧ cost ≤ need ∧
    if q.gas.toNat < need then q.send = (q.accounts,⟨0⟩,q.journal,false,.empty)
    else ∃ g : UInt256, g.toNat = q.gas.toNat - cost ∧
      q.send = (q.accounts,g,q.journal,false,Pure.packed data)

theorem Ready.refused (h : Ready s p coin other tail)
    (keys : Scope) (z : DSL.State) (reason : DSL.Failure) (valid : DSL.Examples.Token.Reachable z)
    (state : Resident keys ((child p coin tail s).start rt) z)
    (layout : Covers keys p.input (Slots.env ((child p coin tail s).start rt)) p.method)
    (denied : Admitted p s z ⟨.failure reason,[]⟩ z) :
    Refused (child p coin tail s) reason := by
  obtain ⟨out,t,spec,_,receipt⟩ := h.dispatch keys z valid state layout
  obtain ⟨rfl,rfl⟩ := (spec _ _).mp denied
  cases receipt with
  | @revert _ data cost need wire funded run =>
    specialize run (child p coin tail s).gas
    refine .inr ⟨data,cost,need,wire,funded,?_⟩
    dsimp only at run
    split at run
    next short => rw [ite_eq_left short]; exact run.2.2
    next enough =>
      rw [ite_eq_right enough]
      obtain ⟨_,g,remaining,_,send⟩ := run
      exact ⟨g,remaining,send⟩
  | readonly static run =>
    exact .inl ⟨rfl,static,(run (child p coin tail s).gas).2.2⟩

end FormalEVM.Bridge.ERC20.Pool

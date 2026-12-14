import TokenMessage
import StaticStep

/-! Zero-value CALL and STATICCALL from any parent whose input and 32-byte
    output windows are already active. The parent forwards all available
    gas subject to EIP-150. The memory window may contain arbitrary bytes. -/
namespace FormalEVM.Bridge.ERC20
open Ethereum (UInt256 State AccountAddress)
open Ethereum.EVM (memoryExpansionCost)
open FormalEVM.EVM
open Slots.Message
open Slots.Token.Runtime (rt)
open Pure.Static (price grant)

structure Site where
  address : UInt256
  offset : UInt256
  size : UInt256
  tail : List UInt256

namespace Site

def target (c : Site) := AccountAddress.ofUInt256 c.address

def fits (c : Site) (s : State) :=
  UInt256.ofNat (Ethereum.MachineState.M
    (Ethereum.MachineState.M s.machineState.activeWords.toNat c.offset.toNat c.size.toNat)
    0 32) = s.machineState.activeWords

def request (c : Site) (s : State) (perm : Bool) : Request :=
  ⟨s.accountMap, s.substate.addAccessedAccount c.target,
   AccountAddress.ofUInt256 (.ofNat s.executionEnv.codeOwner), c.target,
   .ofNat (grant s c.target), s.machineState.memory.readWithPadding c.offset.toNat c.size.toNat,
   s.executionEnv.depth + 1, s.executionEnv.block, s.executionEnv.tx, perm⟩

def reply (c : Site) (s : State) (perm : Bool) : Reply :=
  if s.executionEnv.depth < 1024 then (c.request s perm).send
  else (s.accountMap, .ofNat (grant s c.target), s.substate.addAccessedAccount c.target,
    false, .empty)

def resume (c : Site) (s : State) (r : Reply) : State :=
  let (σ,g,A,ok,data) := r
  let n := min (⟨32⟩ : UInt256) (UInt256.ofNat data.size)
  {s with
    accountMap := σ
    substate := A
    machineState.stack := (if !ok then ⟨0⟩ else ⟨1⟩) :: c.tail
    machineState.pc := s.machineState.pc + ⟨1⟩
    machineState.memory := data.write 0 s.machineState.memory 0 n.toNat
    machineState.returnData := data
    machineState.gasAvailable :=
      s.machineState.gasAvailable.subNat (grant s c.target + price s c.target - g.toNat)
    machineState.execLength := s.machineState.execLength + 1}

/-- On depth failure no message is sent. On other failures the target
    account stays warm and the child returns its exact revert bytes. -/
def Step (c : Site) (s : State) (perm : Bool) : Prop :=
  refStep s = if gas s < price s c.target then .error .OutOfGass
    else .ok (c.resume s (c.reply s perm), .none)

def inputs (c : Site) : List UInt256 :=
  c.offset :: c.size :: ⟨0⟩ :: ⟨32⟩ :: c.tail

structure Call (c : Site) (s : State) : Prop where
  op : (image s)[(frame s).pc]? = some 0xf1
  stack : s.machineState.stack =
    s.machineState.gasAvailable.toUInt256 :: c.address :: ⟨0⟩ :: c.inputs
  height : c.tail.length + 7 ≤ 1024
  mem : c.fits s

structure Static (c : Site) (s : State) : Prop where
  op : (image s)[(frame s).pc]? = some 0xfa
  stack : s.machineState.stack =
    s.machineState.gasAvailable.toUInt256 :: c.address :: c.inputs
  height : c.tail.length + 6 ≤ 1024
  mem : c.fits s

variable {c : Site} {s : State}

theorem small (c : Site) (s : State) (perm : Bool) :
    (c.request s perm).raw.data.toList.length < modulus := by
  simp only [request,Pure.padded,slice,List.length_append,List.length_replicate,List.length_take]
  have bound : c.size.toNat < modulus := Word.fits _
  omega

private theorem avoided (c : Site) (s : State) (h : c.fits s) :
    Ethereum.EVM.Cₘ (UInt256.ofNat (Ethereum.MachineState.M
      (Ethereum.MachineState.M s.machineState.activeWords.toNat c.offset.toNat c.size.toNat)
      0 32)) - Ethereum.EVM.Cₘ s.machineState.activeWords = 0 := by
  rw [h, Nat.sub_self]

set_option maxHeartbeats 2000000 in
theorem Call.step (h : c.Call s) : c.Step s s.executionEnv.perm := by
  have free : memoryExpansionCost s .CALL = 0 := by
    unfold memoryExpansionCost
    simp only [memoryExpansionCost.μᵢ',h.stack,inputs]
    exact avoided c s h.mem
  rw [Step,refStep,Ethereum.EVM.step_call s (by unfold Ethereum.EVM.decode; rw [lookup h.op]; rfl),
    h.stack]
  simp only [inputs, free, Nat.not_lt_zero, ↓reduceIte, Ethereum.Sat256.subNat_zero, show AccountAddress.ofUInt256 c.address = c.target from rfl]
  by_cases lack : gas s < price s c.target
  · simp only [Pure.Static.low lack,lack,↓reduceIte]
  have enough := Nat.le_of_not_lt lack
  have full : ¬s.machineState.gasAvailable.toNat < grant s c.target + price s c.target :=
    Nat.not_lt_of_ge (Nat.add_le_of_le_sub enough (Pure.Static.bounded s c.target))
  have height : ¬c.tail.length+1+1+1+1+1+1+1-7+1 > 1024 := by have := h.height; omega
  have same := h.mem
  unfold fits at same
  simp only [lack,Pure.Static.cost enough,full,↓reduceIte,Pure.Static.callGas enough,
    List.length_cons,height,ne_eq,not_true_eq_false,and_false,Pure.Static.noNegative,
    Pure.Static.zeroLE,true_and,decide_false,Bool.or_false,Pure.Static.touched,
    Word.z_nat,show (⟨32⟩ : UInt256).toNat = 32 from rfl,same]
  by_cases depth : s.executionEnv.depth < 1024
  · simp only [depth,beq_eq_false_iff_ne.mpr (ne_of_lt depth),Bool.or_false,↓reduceIte,
      resume,reply,request,Request.send]
  · simp only [depth,↓reduceIte,resume,reply]
    rfl

set_option maxHeartbeats 2000000 in
theorem Static.step (h : c.Static s) : c.Step s false := by
  have free : memoryExpansionCost s .STATICCALL = 0 := by
    unfold memoryExpansionCost
    simp only [memoryExpansionCost.μᵢ',h.stack,inputs]
    exact avoided c s h.mem
  rw [Step,refStep,Ethereum.EVM.step_staticcall s
    (by unfold Ethereum.EVM.decode; rw [lookup h.op]; rfl), h.stack]
  simp only [inputs,free,Nat.not_lt_zero,↓reduceIte,Ethereum.Sat256.subNat_zero,show AccountAddress.ofUInt256 c.address = c.target from rfl]
  by_cases lack : gas s < price s c.target
  · simp only [Pure.Static.low lack,lack,↓reduceIte]
  have enough := Nat.le_of_not_lt lack
  have full : ¬s.machineState.gasAvailable.toNat < grant s c.target + price s c.target :=
    Nat.not_lt_of_ge (Nat.add_le_of_le_sub enough (Pure.Static.bounded s c.target))
  have height : ¬c.tail.length+1+1+1+1+1+1-6+1 > 1024 := by have := h.height; omega
  have same := h.mem
  unfold fits at same
  simp only [lack,Pure.Static.cost enough,full,↓reduceIte,Pure.Static.callGas enough,
    List.length_cons,height,Pure.Static.noNegative,Pure.Static.zeroLE,true_and,decide_false,
    Bool.or_false,Pure.Static.touched,Word.z_nat,show (⟨32⟩ : UInt256).toNat = 32 from rfl,same]
  by_cases depth : s.executionEnv.depth < 1024
  · simp only [depth,beq_eq_false_iff_ne.mpr (ne_of_lt depth),Bool.or_false,↓reduceIte,
      resume,reply,request,Request.send]
  · simp only [depth,↓reduceIte,resume,reply]
    rfl


open FormalEVM.Token

/-- Even without any layout hypotheses, the caller gets an exact
    reference step, and any code/state at another address is isolated.
    The layout requirements are used only by the final DSL judgment. -/
structure Checked (c : Site) (s : State) (perm : Bool) : Prop where
  step : c.Step s perm
  machine : Settles (c.request s perm) rt ((c.request s perm).localRun rt)
  dispatch : ∀ (keys : Scope) (z : DSL.State), DSL.Examples.Token.Reachable z →
    let start := (c.request s perm).start rt
    Resident keys start z →
    (∀ m, Decodes m (Pure.input start) → Covers keys (Pure.input start) (Slots.env start) m) →
      ClassifiedMessage (c.request s perm) keys z

private theorem check {perm : Bool} (step : c.Step s perm)
    (h : Pure.Installed s.accountMap c.target rt) : c.Checked s perm := by
  have found : Pure.Installed (c.request s perm).accounts (c.request s perm).target rt := h
  exact ⟨step,execute Slots.Token.Runtime.equivalent found (c.small s perm),
    fun keys z valid state layout => message found (c.small s perm) keys z valid state layout⟩

theorem Checked.other {perm : Bool} (h : c.Checked s perm)
    (a : AccountAddress) (ne : a ≠ c.target) :
    (c.resume s (c.reply s perm)).accountMap.get? a = s.accountMap.get? a := by
  rw [reply]
  split
  · exact h.machine.other a ne
  · rfl

theorem Checked.keeps {perm : Bool} (h : c.Checked s perm)
    {a : AccountAddress} {code : Bytes} (ne : a ≠ c.target)
    (installed : Pure.Installed s.accountMap a code) :
    Pure.Installed (c.resume s (c.reply s perm)).accountMap a code := by
  obtain ⟨b,found,ready⟩ := installed.found
  exact ⟨installed.ordinary,b,(h.other a ne).trans found,ready⟩

theorem Checked.retains {perm : Bool} (h : c.Checked s perm)
    (installed : Pure.Installed s.accountMap c.target rt) :
    Pure.Installed (c.resume s (c.reply s perm)).accountMap c.target rt := by
  rw [reply]
  split
  · exact h.machine.installed installed
  · exact installed

end Site

variable {c : Site} {s : State}

theorem call (ready : c.Call s) (installed : Pure.Installed s.accountMap c.target rt) :
    c.Checked s s.executionEnv.perm := Site.check ready.step installed

theorem staticcall (ready : c.Static s) (installed : Pure.Installed s.accountMap c.target rt) :
    c.Checked s false := Site.check ready.step installed


open FormalEVM.Token
open DSL.Examples.Token (bal)

set_option maxRecDepth 8000 in
/-- A real STATICCALL to balanceOf. Only the requested cell must represent
    the model. On success the child touches exactly its balance slot and
    returns one ABI word. Insufficient child gas rolls this touch back.
    CALL-depth refusal and parent OOG are given by Site.Step and Site.reply. -/
theorem staticBalance (ready : c.Static s) (installed : Pure.Installed s.accountMap c.target rt)
    (z : DSL.State) (valid : DSL.Examples.Token.Reachable z)
    (ok : Decodes .balanceOf (Pure.input ((c.request s false).start rt)))
    (rep : let t := (c.request s false).start rt
           Reading t (.balance (arg (Pure.input t) 4)) z) :
    let q := c.request s false
    let t := q.start rt
    let i := Pure.input t
    let who := arg i 4
    c.Step s false ∧
    (∀ a b, Admits .balanceOf i (Slots.env t) z a b ↔
      a = {result := .success (z (bal who))} ∧ b = z) ∧
    Settles q rt (readResult (Slots.project t) 173 (balanceSlot who)
      (z (bal who)) (grant s c.target)) := by
  let q := c.request s false
  let t := q.start rt
  have code : Slots.Token.Runtime.rt = Token.code := rfl
  obtain ⟨spec,run⟩ := balanceOfCertified ok (Slots.env t) (Slots.project t)
    z valid q.source.isLt rep
  have checked := staticcall ready installed
  refine ⟨checked.step,spec,?_⟩
  have paired := checked.machine
  have exactRun : q.localRun rt = readResult (Slots.project t) 173
      (balanceSlot (arg (Pure.input t) 4)) (z (bal (arg (Pure.input t) 4))) (grant s c.target) := by
    change Storage.run rt (Pure.input t) (Slots.env t) q.gas.toNat (Slots.project t) = _
    have forwarded : q.gas.toNat = grant s c.target :=
      UInt256.toNat_ofNat_of_lt (Pure.Static.fits s c.target)
    rw [forwarded,code]
    exact run _
  rw [← exactRun]
  exact paired

end FormalEVM.Bridge.ERC20

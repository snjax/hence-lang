import Block
import Encoding

namespace FormalEVM.Bridge.Pure
open Ethereum (State UInt256)
open FormalEVM.EVM

/-- All bytes are preserved, even malformed inputs and trailing data. -/
def input (s : State) : Input := ⟨s.executionEnv.calldata.data.toList, s.executionEnv.weiValue.toNat⟩

structure Untouched (s t : State) : Prop where
  accounts : t.accountMap = s.accountMap
  substate : t.substate = s.substate
  env : t.executionEnv = s.executionEnv

/-- A local exception has to be exactly an out-of-gas error.
    Unsupported local instructions and reference fuel errors cannot pass. -/
def Matches (s : State) (result : Result)
    (out : Except Ethereum.EVM.ExecutionException (Ethereum.ExecutionResult State)) : Prop :=
  match result with
  | .exception => out = .error .OutOfGass
  | .unsupported => False
  | .done false data left => ∃ t bytes, out = .ok (.success t bytes) ∧
      bytes.data.toList = data ∧ gas t = left ∧ Untouched s t
  | .done true data left => ∃ g bytes, out = .ok (.revert g bytes) ∧
      bytes.data.toList = data ∧ g.toNat = left

theorem Matches.before {s t : State} {r out} (ok : Matches t r out)
    (same : Untouched s t) : Matches s r out := by
  match r with
  | .exception | .unsupported | .done true .. => exact ok
  | .done false .. =>
    obtain ⟨u,b,h,data,left,hu⟩ := ok
    exact ⟨u,b,h,data,left,hu.accounts.trans same.accounts,hu.substate.trans same.substate,
      hu.env.trans same.env⟩

/-- Initial conditions for the machine frame. The environment, including
    caller, value, calldata and gas, is supplied by the reference machine. -/
structure Entry (code : Bytes) (s : State) : Prop where
  installed : image s = code
  initial : frame s = {}
  active : s.machineState.activeWords.toNat = 0
  length : (input s).data.length < modulus

def Equivalent (code : Bytes) : Prop :=
  ∀ s : State, Entry code s → ∀ fuel, gas s < fuel →
    Matches s (run code (input s) (gas s)) (reference s fuel)

structure Ready (code : Bytes) (i : Input) (a : Frame) (s : State) : Prop where
  installed : image s = code
  args : input s = i
  projected : frame s = a
  active : s.machineState.activeWords.toNat = words a.memory.length
  size : code.length < modulus
  bound : i.data.length < modulus

def Complete (code : Bytes) (i : Input) (a : Frame) : Prop :=
  ∀ s : State, Ready code i a s → ∀ localFuel fuel, gas s < localFuel → gas s < fuel →
    Matches s (drive code i localFuel (gas s) a) (reference s fuel)

variable {code : Bytes} {i : Input} {a b : Frame} {fee : Nat}

theorem checked (size : code.length < modulus) (valid : ∀ i, Complete code i {}) :
    Equivalent code := by
  intro s h fuel limit
  have ready : Ready code (input s) {} s :=
    ⟨h.installed,rfl,h.initial,h.active,size,h.length⟩
  exact valid _ s ready (gas s+1) fuel (Nat.lt_succ_self _) limit

def Transition (code : Bytes) (i : Input) (a : Frame) (fee : Nat) (b : Frame) : Prop :=
  ∀ s : State, Ready code i a s →
    ∃ t, refStep s = (if gas s < fee then .error .OutOfGass else .ok (t,.none)) ∧
      Ready code i b t ∧ gas t = gas s - fee ∧ Untouched s t

theorem proceed (edge : step code i a = .next fee b)
    (bounds : 0 < fee ∧ b.stack.length ≤ 1024)
    (forward : step code i a = .next fee b → b.stack.length ≤ 1024 →
      Transition code i a fee b)
    (tail : Complete code i b) : Complete code i a := by
  rintro s ready (_|n) (_|fuel) limit budget
  · omega
  · omega
  · omega
  obtain ⟨t,external,after,spent,same⟩ := forward edge bounds.2 s ready
  rw [drive,edge]
  dsimp only
  by_cases short : gas s < fee
  · rw [ite_eq_left (Or.inl short)]
    rw [ite_eq_left short] at external
    change reference s _ = _
    unfold refStep at external
    unfold reference
    rw [Ethereum.EVM.X]
    simp only [external, bind,Except.bind]
  rw [ite_eq_right (not_or.mpr ⟨short,Nat.not_lt.mpr bounds.2⟩)]
  rw [ite_eq_right short] at external
  have cont : reference s (fuel+1) = reference t fuel := by
    unfold refStep at external
    unfold reference
    rw [Ethereum.EVM.X]
    simp only [external, bind,Except.bind]
    rw [← same.env]
  rw [cont,← spent]
  exact (tail t after n fuel (by omega) (by omega)).before same

theorem pcSmall {s : State} {op : UInt8} (size : (image s).length < modulus)
    (hit : (image s)[(frame s).pc]? = some op) : s.machineState.pc.toNat + 1 < modulus :=
  Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (List.getElem?_eq_some_iff.mp hit).choose) size

theorem throughAdvance {s : State} {st : List UInt256}
    (ready : Ready code i a s) (height : b.stack.length ≤ 1024)
    (small : s.machineState.pc.toNat + 1 < modulus)
    (project : b = ⟨s.machineState.pc.toNat+1,st.map UInt256.toNat,s.machineState.memory.data.toList⟩)
    (external : refStep s =
      if gas s < fee then .error .OutOfGass else
      if st.length > 1024 then .error .StackOverflow else .ok (advance s fee st,.none)) :
    ∃ t, refStep s = (if gas s < fee then .error .OutOfGass else .ok (t,.none)) ∧
      Ready code i b t ∧ gas t = gas s - fee ∧ Untouched s t := by
  subst b
  have enough : st.length ≤ 1024 := by simpa using height
  rw [ite_eq_right (Nat.not_lt.mpr enough)] at external
  obtain ⟨projection,spent⟩ := advanced (cost:=fee) (st:=st) small
  refine ⟨advance s fee st,external,⟨ready.installed,ready.args,projection,?_,
    ready.size,ready.bound⟩,spent,rfl,rfl,rfl⟩
  have active := ready.active
  rw [← ready.projected] at active
  exact active

theorem simple {op : UInt8} {arity : Nat} (ok : Supported op arity)
    (hit : code[a.pc]? = some op) (args : arity ≤ a.stack.length)
    (edge : step code i a = .next fee b) (height : b.stack.length ≤ 1024) :
    Transition code i a fee b := by
  intro s ready
  rw [← ready.installed,← ready.projected] at hit edge
  rw [← ready.projected] at args
  obtain ⟨cost,st,actual,external⟩ := aligned s i ⟨op,arity,ok,hit,args⟩
  rw [edge] at actual
  obtain ⟨rfl,project⟩ := Action.next.inj actual
  exact throughAdvance ready height (pcSmall (by rw [ready.installed]; exact ready.size) hit)
    project external


end FormalEVM.Bridge.Pure

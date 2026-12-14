import StorageStep
import Branches

/-!
A stateful simulation rule. Only the pc and operand stack are supplied by
the proof generator. Memory, storage, original slots and gas are universally
quantified at every cut. The two machines can materialize trailing zeroes
differently, e.g. when KECCAK256 first extends memory.
-/
namespace FormalEVM.Bridge.Slots
open Ethereum (State UInt256 Account)
open FormalEVM.EVM

def SameBytes (x y : Bytes) := ∀ i : Nat, x[i]?.getD 0 = y[i]?.getD 0

structure Ready (code : Bytes) (i : Input) (pc : Nat) (stack : List Nat)
    (m : Bytes) (s : State) : Prop where
  installed : image s = code
  args : Pure.input s = i
  pos : s.machineState.pc.toNat = pc
  stackEq : s.machineState.stack.map UInt256.toNat = stack
  contents : SameBytes s.machineState.memory.data.toList m
  active : s.machineState.activeWords.toNat = words m.length
  size : code.length < modulus
  bound : i.data.length < modulus
  limit : m.length ≤ 2^32

def Matches (s : State) (entry : Storage.State) (r : Storage.Outcome)
    (out : Except Ethereum.EVM.ExecutionException (Ethereum.ExecutionResult State)) : Prop :=
  match r.1 with
  | .exception => r.2 = entry ∧ (out = .error .OutOfGass ∨ out = .error .StaticModeViolation)
  | .unsupported => False
  | .done false data left => ∃ t bytes, out = .ok (.success t bytes) ∧
      bytes.data.toList = data ∧ gas t = left ∧ Outside s t ∧ Mirror t r.2
  | .done true data left => r.2 = entry ∧ ∃ g bytes, out = .ok (.revert g bytes) ∧
      bytes.data.toList = data ∧ g.toNat = left

private def Closed (code : Bytes) (i : Input) (pc : Nat) (stack : List Nat) : Prop :=
  ∀ (m : Bytes) (s : State) (st entry : Storage.State),
    Ready code i pc stack m s → Mirror s st →
    ∀ localFuel fuel, gas s < localFuel → gas s < fuel →
    Matches s entry (Storage.drive code i (env s) entry localFuel (gas s) ⟨pc,stack,m⟩ st)
      (reference s fuel)

def Equivalent (code : Bytes) : Prop :=
  ∀ (s : State) (st : Storage.State), Pure.Entry code s → Mirror s st →
    ∀ fuel, gas s < fuel →
    Matches s st (Storage.run code (Pure.input s) (env s) (gas s) st) (reference s fuel)

variable {s t : State} {code m : Bytes} {i : Input} {pc fee guard dest : Nat}
  {stack next : List Nat} {st post entry : Storage.State} {op : UInt8}

theorem Ready.hit (h : Ready code i pc stack m s) (atPC : code[pc]? = some op) :
    (image s)[(frame s).pc]? = some op := by
  simpa only [frame,h.installed,h.pos] using atPC

theorem Ready.small (h : Ready code i pc stack m s) (atPC : code[pc]? = some op) :
    s.machineState.pc.toNat + 1 < modulus :=
  Pure.pcSmall (by rw [h.installed]; exact h.size) (h.hit atPC)

theorem Outside.original (h : Outside s t) : Slots.env t = Slots.env s := by
  have creation := congrArg Ethereum.Substate.createdAccounts h.rest
  change t.substate.createdAccounts = s.substate.createdAccounts at creation
  simp only [Slots.env,Ethereum.State.originalStorage,h.env,creation]

theorem Matches.before {r out} (h : Matches t entry r out) (same : Outside s t)
    (updated : Mirror t post) : Matches s entry r out := by
  rcases r with ⟨result,after⟩
  match result with
  | .unsupported | .exception | .done true .. => exact h
  | .done false .. =>
    obtain ⟨u,data,success,bytes,gasLeft,untouched,final⟩ := h
    exact ⟨u,data,success,bytes,gasLeft,same.trans updated.existsOwner untouched,final⟩

structure Move (nextGoal : Nat → List Nat → Prop) (s : State) (st : Storage.State) (code : Bytes) (i : Input)
    (pc : Nat) (stack : List Nat) (m : Bytes) : Prop where
  proof : ∃ (fee guard : Nat) (forbidden : Bool) (dest : Nat) (next : List Nat) (data : Bytes)
      (t : State) (post : Storage.State),
    0 < fee ∧ next.length ≤ 1024 ∧
    Storage.step code i (env s) ⟨pc,stack,m⟩ st =
      (if forbidden then .exception else .next fee guard ⟨dest,next,data⟩ post) ∧
    refStep s = (if gas s < fee then .error .OutOfGass
      else if forbidden then .error .StaticModeViolation
      else if gas s < guard then .error .OutOfGass else .ok (t,.none)) ∧
    Ready code i dest next data t ∧ gas t = gas s - fee ∧ Outside s t ∧ Mirror t post ∧
    (data = [] → m = [] ∧ t.machineState.memory = s.machineState.memory) ∧
    nextGoal dest next

/-- A rule can certify either execution to an exit or execution along an
    arbitrary storage path up to the next external effect. -/
structure Scheme (code : Bytes) (i : Input) where
  goal : Nat → List Nat → Prop
  step : ∀ {pc stack}, (∀ m s st, Ready code i pc stack m s → Mirror s st →
    Move goal s st code i pc stack m) → goal pc stack

def Proves (k : Scheme code i) (pc : Nat) (stack : List Nat) := k.goal pc stack

private theorem closedStep (move : ∀ m s st, Ready code i pc stack m s → Mirror s st →
    Move (Closed code i) s st code i pc stack m) : Closed code i pc stack := by
  rintro m s st entry h state (_|n) (_|fuel) limit budget
  · omega
  · omega
  · omega
  obtain ⟨⟨fee,guard,forbidden,dest,next,data,t,post,pos,len,step,external,
    ready,spent,same,updated,_,tail⟩⟩ := move m s st h state
  rw [Storage.drive,step]
  unfold refStep at external
  have cont : reference s (fuel+1) =
      if gas s < fee then .error .OutOfGass
      else if forbidden then .error .StaticModeViolation
      else if gas s < guard then .error .OutOfGass else reference t fuel := by
    unfold reference
    rw [Ethereum.EVM.X,external]
    split_ifs <;> simp only [bind,Except.bind]
    rw [← same.env]
  rw [cont]
  cases forbidden
  · simp only [Bool.false_eq_true,↓reduceIte]
    by_cases low : gas s < fee
    · rw [ite_eq_left low,ite_eq_left (Or.inl low)]
      exact ⟨rfl,Or.inl rfl⟩
    rw [ite_eq_right low]
    by_cases sentry : gas s < guard
    · rw [ite_eq_left sentry,ite_eq_left (Or.inr (Or.inl sentry))]
      exact ⟨rfl,Or.inl rfl⟩
    rw [ite_eq_right sentry,ite_eq_right (not_or.mpr ⟨low,not_or.mpr
        ⟨sentry,Nat.not_lt.mpr len⟩⟩), ← spent, ← same.original]
    exact (tail data t post entry ready updated n fuel (by omega) (by omega)).before same updated
  · simp only [↓reduceIte]
    split <;> exact ⟨rfl,by first | exact Or.inl rfl | exact Or.inr rfl⟩


def full (code : Bytes) (i : Input) : Scheme code i :=
  ⟨Closed code i,closedStep⟩

abbrev Complete (code : Bytes) (i : Input) := Proves (full code i)

theorem checked (size : code.length < modulus)
    (proof : ∀ i, Complete code i 0 []) : Equivalent code := by
  intro s st h hs fuel limit
  obtain ⟨pc,stack,mem⟩ := Frame.mk.inj h.initial
  have ready : Ready code (Pure.input s) 0 [] [] s :=
    ⟨h.installed,rfl,pc,stack,by rw [mem]; exact fun _ => rfl,h.active,size,h.length,by decide⟩
  exact proof _ [] s st st ready hs _ _ (Nat.lt_succ_self _) limit


variable {k : Scheme code i}

theorem proceed (move : ∀ m s st, Ready code i pc stack m s → Mirror s st →
    Move k.goal s st code i pc stack m) : Proves k pc stack := k.step move

theorem viaEdge {forbidden : Bool}
    (h : Ready code i pc stack m s) (pos : 0 < fee) (len : next.length ≤ 1024)
    (edge : Edge s st fee guard forbidden next t post)
    (step : Storage.step code i (env s) ⟨pc,stack,m⟩ st =
      (if forbidden then .exception else .next fee guard ⟨pc+1,next,m⟩ post))
    (tail : Proves k (pc+1) next) : Move k.goal s st code i pc stack m := by
  obtain ⟨pos',st',mem⟩ := Frame.mk.inj edge.cpu
  refine ⟨fee,guard,forbidden,pc+1,next,m,t,post,pos,len,step,edge.external,
    ⟨?_,?_,pos'.trans (congrArg Nat.succ h.pos),st',?_,?_,h.size,h.bound,h.limit⟩,
    edge.gasLeft,edge.same,edge.updated,fun he => ⟨he,ByteArray.eq_of_toList_eq mem⟩,tail⟩
  · unfold image; rw [edge.same.env]; exact h.installed
  · unfold Pure.input; rw [edge.same.env]; exact h.args
  · rw [mem]; exact h.contents
  · rw [edge.active]; exact h.active

theorem sload {key : Nat} (hit : code[pc]? = some 0x54) (height : stack.length+1 ≤ 1024)
    (tail : ∀ v, Proves k (pc+1) (v::stack)) : Proves k pc (key::stack) := by
  apply proceed
  intro m s st ready h
  obtain ⟨k,t,eq,kv,rest⟩ := Pure.map_cons ready.stackEq
  subst key stack
  rw [List.length_map] at height
  obtain ⟨u,edge⟩ := load h (by rw [ready.installed]; exact ready.size) (ready.hit hit) eq height
  apply viaEdge ready (by unfold Storage.sloadCost; split <;> decide)
    (by rw [List.length_cons,List.length_map]; exact height) edge _ (tail _)
  unfold Storage.step step
  rw [hit]
  rfl

theorem sstore {key value : Nat} (hit : code[pc]? = some 0x55) (height : stack.length ≤ 1024)
    (tail : Proves k (pc+1) stack) : Proves k pc (key::value::stack) := by
  apply proceed
  intro m s st ready h
  obtain ⟨k,x,eq,kv,rest⟩ := Pure.map_cons ready.stackEq
  obtain ⟨v,t,eq',vv,rest'⟩ := Pure.map_cons rest
  rw [eq'] at eq
  subst key value stack
  rw [List.length_map] at height
  obtain ⟨u,edge⟩ := save h (by rw [ready.installed]; exact ready.size) (ready.hit hit) eq height
  apply viaEdge ready (by unfold Storage.sstoreCost; split_ifs <;> omega)
    (by rw [List.length_map]; exact height) edge _ tail
  unfold Storage.step step
  rw [hit]
  rfl

end FormalEVM.Bridge.Slots

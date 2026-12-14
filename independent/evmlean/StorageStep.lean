import Effects

namespace FormalEVM.Bridge.Slots
open Ethereum (State UInt256 Account)
open FormalEVM.EVM

/-- A single local reduction and its exact external transition, including
    the order in which gas exhaustion and static violations are reported.
    The output states on the success branch are independent of the budget. -/
structure Edge (s : State) (st : Storage.State) (fee guard : Nat) (forbidden : Bool)
    (stack : List Nat) (t : State) (next : Storage.State) : Prop where
  instruction : ∀ i, Storage.step (image s) i (env s) (frame s) st =
    if forbidden then .exception else .next fee guard
      ⟨s.machineState.pc.toNat+1,stack,s.machineState.memory.data.toList⟩ next
  external : refStep s =
    if gas s < fee then .error .OutOfGass
    else if forbidden then .error .StaticModeViolation
    else if gas s < guard then .error .OutOfGass
    else .ok (t,.none)
  cpu : frame t = ⟨s.machineState.pc.toNat+1,stack,s.machineState.memory.data.toList⟩
  active : t.machineState.activeWords = s.machineState.activeWords
  gasLeft : gas t = gas s - fee
  same : Outside s t
  updated : Mirror t next

variable {s : State} {st : Storage.State} {k v : UInt256} {ts : List UInt256}

theorem load (h : Mirror s st) (size : (image s).length < modulus)
    (op : (image s)[(frame s).pc]? = some 0x54)
    (stack : s.machineState.stack = k::ts) (height : ts.length + 1 ≤ 1024) :
    ∃ t, Edge s st (Storage.sloadCost (st.warm k.toNat)) 0 false
      (st.current k.toNat :: ts.map UInt256.toNat) t (st.touch k.toNat) := by
  obtain ⟨a,atOwner⟩ := h.existsOwner
  have val := h.current k
  rw [owner atOwner] at val
  let price := Storage.sloadCost (st.warm k.toNat)
  let out := (a.storage.getD k ⟨0⟩)::ts
  have adv := advanced (cost:=price) (st:=out) (Pure.pcSmall size op)
  refine ⟨advance (touch s k) price out,?_,?_,?_,rfl,adv.2,
    (touchOutside s k).trans (h.touch k).existsOwner (.same ⟨rfl,rfl,rfl⟩),
    (h.touch k).same ⟨rfl,rfl,rfl⟩⟩
  · intro i
    simp only [frame,stack,List.map_cons] at op ⊢
    unfold Storage.step step
    rw [op]
    rfl
  · rw [refStep,Ethereum.EVM.step_sload s (by unfold Ethereum.EVM.decode; rw [lookup op]; rfl),stack]
    have len : ¬ (k::ts).length - 1 + 1 > 1024 := by simp only [List.length_cons]; omega
    dsimp only
    rw [readFee h,ite_eq_right len,atOwner,ite_eq_right (Nat.not_lt_zero _)]
    rfl
  · rw [val]
    exact adv.1

set_option maxHeartbeats 1000000 in
theorem save (h : Mirror s st) (size : (image s).length < modulus)
    (op : (image s)[(frame s).pc]? = some 0x55)
    (stack : s.machineState.stack = k::v::ts) (height : ts.length ≤ 1024) :
    ∃ t, Edge s st (Storage.sstoreCost (st.warm k.toNat) ((env s).original k.toNat)
      (st.current k.toNat) v.toNat) 2301 (env s).static (ts.map UInt256.toNat) t
      (st.store (env s) k.toNat v.toNat) := by
  obtain ⟨a,atOwner⟩ := h.existsOwner
  let price := Storage.sstoreCost (st.warm k.toNat) ((env s).original k.toNat)
    (st.current k.toNat) v.toNat
  have adv := advanced (cost:=price) (st:=ts) (Pure.pcSmall size op)
  refine ⟨advance (store s k v) price ts,?_,?_,adv.1,rfl,adv.2,
    (storeOutside s k v).trans (h.store k v).existsOwner (.same ⟨rfl,rfl,rfl⟩),
    (h.store k v).same ⟨rfl,rfl,rfl⟩⟩
  · intro i
    simp only [frame,stack,List.map_cons] at op ⊢
    unfold Storage.step step
    rw [op]
    rfl
  rw [refStep,Ethereum.EVM.step_sstore s (by unfold Ethereum.EVM.decode; rw [lookup op]; rfl),stack]
  have len : ¬ (k::v::ts).length - 2 + 0 > 1024 := by simp only [List.length_cons]; omega
  have perm : (env s).static = true ↔ ¬s.executionEnv.perm = true := by simp [env]
  dsimp only
  rw [writeFee h stack,ite_eq_right len,atOwner]
  simp only [perm]
  have stipend : gas s < 2301 ↔ s.machineState.gasAvailable.toNat ≤ GasConstants.Gcallstipend :=
    Nat.lt_succ_iff
  simp only [stipend]
  unfold store
  rw [owner atOwner]
  rfl

end FormalEVM.Bridge.Slots

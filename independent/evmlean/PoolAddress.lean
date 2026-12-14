import PoolPath

namespace FormalEVM.Bridge.ERC20.Pool
open Ethereum (State UInt256)
open FormalEVM.EVM
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

variable {s u : State} {i : Input} {pc charge : Nat} {stack : List Nat}
  {st : Storage.State} {out : Result} {m : Bytes}

theorem addressStep (ready : Slots.Ready V1.code i pc stack m s)
    (hit : V1.code[pc]? = some 0x30) (height : stack.length + 1 ≤ 1024) :
    ∃ t, refStep s = (if gas s < 2 then .error .OutOfGass else .ok (t,.none)) ∧
      Slots.Ready V1.code i (pc+1) ((Slots.env s).self::stack) m t ∧
      t.machineState.memory = s.machineState.memory ∧ gas t = gas s-2 ∧ Pure.Untouched s t := by
  let x := UInt256.ofNat s.executionEnv.codeOwner.val
  have hfit : x.toNat = (Slots.env s).self := UInt256.toNat_ofNat_of_lt
    (lt_trans s.executionEnv.codeOwner.isLt (by decide : Ethereum.AccountAddress.size < UInt256.size))
  let t := advance s 2 (x::s.machineState.stack)
  refine ⟨t,?_,⟨ready.installed,ready.args,?_,?_,ready.contents,ready.active,ready.size,
    ready.bound,ready.limit⟩,rfl,Ethereum.Sat256.subNat_toNat _ _,⟨rfl,rfl,rfl⟩⟩
  · rw [refStep,Ethereum.EVM.step_address s
      (by unfold Ethereum.EVM.decode; rw [lookup (ready.hit hit)]; rfl)]
    have len : ¬s.machineState.stack.length - 0 + 1 > 1024 := by
      rw [← ready.stackEq,List.length_map] at height; omega
    rw [ite_eq_right len]; rfl
  · simp only [t,advance,Word.add,show (⟨1⟩ : UInt256).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (ready.small hit)]; rw [ready.pos]
  · simp only [t,advance,List.map_cons,hfit,ready.stackEq]

theorem Access.address (h : Access s i charge charge ⟨pc,stack,m⟩ st out)
    (hit : V1.code[pc]? = some 0x30) (height : stack.length + 1 ≤ 1024) :
    Access s i (charge+2) (charge+2) ⟨pc+1,(Slots.env s).self::stack,m⟩ st out := by
  unfold Access at *
  by_cases low : gas s < charge
  · rw [ite_eq_left low] at h
    rwa [ite_eq_left (show gas s < charge+2 by omega)]
  rw [ite_eq_right low] at h
  obtain ⟨u,(_|k),r,hist,same,mem,left,lt,eq⟩ := h
  · omega
  obtain ⟨t,step,ready,memory,spent,hv⟩ := addressStep r hit height
  rw [eq]
  split
  next short =>
    rw [ite_eq_left (show gas u < 2 by omega)] at step
    exact Pure.Client.fail step
  next enough =>
    rw [ite_eq_right (show ¬gas u < 2 by omega)] at step
    rw [same.original] at ready
    exact ⟨t,k,ready,hist.same hv,same.trans hist.existsOwner (.same hv),
      fun e => by rw [memory,mem e],by omega,by omega,Pure.Client.resume step hv.env⟩

theorem Access.denied (h : Access s i charge charge ⟨58,stack,[]⟩ st out)
    (height : stack.length ≤ 1022) :
    Denied (gas s) (charge+5) out := by
  unfold Access at h
  unfold Denied
  by_cases low : gas s < charge
  · rw [ite_eq_left low] at h
    rwa [ite_eq_left (show gas s < charge+5 by omega)]
  rw [ite_eq_right low] at h
  obtain ⟨u,k,r,_,_,mem,left,lt,eq⟩ := h
  have ready : Pure.Ready V1.code i ⟨58,stack,[]⟩ u :=
    ⟨r.installed,r.args,by unfold frame; rw [r.pos,r.stackEq,mem rfl],r.active,r.size,r.bound⟩
  have result : Resume u i 0 ⟨58,stack,[]⟩ out := by
    rw [Resume,ite_eq_right (Nat.not_lt_zero _)]
    exact ⟨u,k,ready,⟨rfl,rfl,rfl⟩,rfl,lt,eq⟩
  have stop := result.denied height
  unfold Denied at stop
  split
  next small => rwa [ite_eq_left (show gas u < 0+5 by omega)] at stop
  next enough =>
    rw [ite_eq_right (show ¬gas u < 0+5 by omega)] at stop
    obtain ⟨g,e,hg⟩ := stop
    exact ⟨g,e,by omega⟩

end FormalEVM.Bridge.ERC20.Pool

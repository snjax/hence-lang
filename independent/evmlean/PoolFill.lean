import PoolPrepare
import PoolTemp

namespace FormalEVM.Bridge.ERC20.Pool
open Ethereum (State UInt256 AccountAddress)
open FormalEVM.EVM
open FormalEVM.V1.Prepare (appendWord)
open Pure.Client (Span)
set_option maxRecDepth 15000
set_option maxHeartbeats 1250000

variable {s : State} {i : Input} {pc cost : Nat} {stack : List Nat}
  {out : Result} {m : Bytes}

private def source (s : State) (owner : Bool) : AccountAddress :=
  if owner then s.executionEnv.codeOwner else s.executionEnv.source

private theorem loadSource (owner : Bool)
    (hit : V1.code[pc]? = some (if owner then 0x30 else 0x33))
    (height : stack.length + 1 ≤ 1024)
    (ready : Pure.Ready V1.code i ⟨pc,stack,m⟩ s) :
    ∃ t, refStep s = (if gas s < 2 then .error .OutOfGass else .ok (t,.none)) ∧
      Pure.Ready V1.code i ⟨pc+1,(source s owner).val::stack,m⟩ t ∧
      gas t = gas s-2 ∧ Pure.Untouched s t := by
  obtain ⟨pos,eq,mem⟩ := Frame.mk.inj ready.projected
  have op : (image s)[(frame s).pc]? = some (if owner then 0x30 else 0x33) := by
    rw [ready.installed,ready.projected]; exact hit
  have small := Pure.pcSmall (by rw [ready.installed]; exact ready.size) op
  let x := UInt256.ofNat (source s owner).val
  have fit : x.toNat = (source s owner).val := UInt256.toNat_ofNat_of_lt
    (lt_trans (source s owner).isLt (by decide : AccountAddress.size < UInt256.size))
  apply Pure.throughAdvance (st:=x::s.machineState.stack) ready (by exact height) small
  · simp only [pos,mem,List.map_cons,fit,eq]
  · have len : ¬s.machineState.stack.length - 0 + 1 > 1024 := by
      rw [←eq,List.length_map] at height; omega
    have rest : ¬(x::s.machineState.stack).length > 1024 := by simp; omega
    rw [ite_eq_right rest]
    cases owner
    · rw [refStep,Ethereum.EVM.step_caller s
        (by unfold Ethereum.EVM.decode; rw [lookup op]; rfl),ite_eq_right len]
      rfl
    · rw [refStep,Ethereum.EVM.step_address s
        (by unfold Ethereum.EVM.decode; rw [lookup op]; rfl),ite_eq_right len]
      rfl

private theorem fetch (r : Resume s i cost ⟨pc,stack,m⟩ out) (owner : Bool)
    (hit : V1.code[pc]? = some (if owner then 0x30 else 0x33))
    (height : stack.length + 1 ≤ 1024) :
    Resume s i (cost+2) ⟨pc+1,(source s owner).val::stack,m⟩ out := by
  unfold Resume at *
  by_cases low : gas s < cost
  · rw [ite_eq_left low] at r
    rwa [ite_eq_left (show gas s < cost+2 by omega)]
  rw [ite_eq_right low] at r
  obtain ⟨u,(_|k),ready,same,left,lt,eq⟩ := r
  · omega
  obtain ⟨t,step,h,spent,hv⟩ := loadSource owner hit height ready
  rw [eq]
  split
  next short =>
    rw [ite_eq_left (show gas u < 2 by omega)] at step
    exact Pure.Client.fail step
  next enough =>
    rw [ite_eq_right (show ¬gas u < 2 by omega)] at step
    have who : source u owner = source s owner := by unfold source; rw [same.env]
    rw [who] at h
    exact ⟨t,k,h,⟨hv.accounts.trans same.accounts,hv.substate.trans same.substate,
      hv.env.trans same.env⟩,by omega,by omega,Pure.Client.resume step hv.env⟩

private theorem initSelector (i : Input) (ok : pc = 301 ∨ pc = 603) (height : stack.length ≤ 6) :
    Span V1.code i ⟨pc,stack,[]⟩ 11 ⟨pc+7,stack,write 32 0x23b872dd⟩ := by
  refine Span.first (fee := 3) (b := ⟨pc+5,0x23b872dd::stack,[]⟩)
    (push4 (by rcases ok with rfl|rfl <;> rfl) (by rcases ok with rfl|rfl <;> decide +kernel)
      (by rcases ok with rfl|rfl <;> decide) (by omega)) (by decide) ?_
  refine Span.first (fee := 2) (b := ⟨pc+6,0::0x23b872dd::stack,[]⟩)
    (Pure.simple .push0 (by rcases ok with rfl|rfl <;> rfl) (by simp)
      (by rcases ok with rfl|rfl <;> rfl) (by simp; omega)) (by decide) ?_
  refine Span.first (fee := 6) (b := ⟨pc+7,stack,write 32 0x23b872dd⟩)
    (putWord (by rcases ok with rfl|rfl <;> rfl) (by omega) (by simp) (by decide)
      (by decide) (by simpa using appendWord (m:=[]) (offset:=0) (v:=0x23b872dd) rfl)) (by decide) ?_
  exact .refl _

private theorem initSource (i : Input) (caller : Nat)
    (ok : pc = 301 ∨ pc = 603) (height : stack.length ≤ 6) :
    Span V1.code i ⟨pc+8,caller::stack,write 32 0x23b872dd⟩ 9
      ⟨pc+11,stack,write 32 0x23b872dd ++ write 32 caller⟩ := by
  refine Span.first (fee := 3) (b := ⟨pc+10,32::caller::stack,write 32 0x23b872dd⟩)
    (push1 (by rcases ok with rfl|rfl <;> rfl) (by rcases ok with rfl|rfl <;> rfl)
      (by rcases ok with rfl|rfl <;> decide) (by simp; omega)) (by decide) ?_
  refine Span.first (fee := 6) (b := ⟨pc+11,stack,write 32 0x23b872dd ++ write 32 caller⟩)
    (putWord (by rcases ok with rfl|rfl <;> rfl) (by omega) (by simp) (by decide)
      (by simp [expand]; decide) (appendWord (by simp))) (by decide) ?_
  exact .refl _

theorem fill (r : Resume s i 0 ⟨pc,stack,[]⟩ out)
    (ok : pc = 301 ∨ pc = 603) (height : stack.length ≤ 6) :
    Resume s i 24 ⟨pc+12,s.executionEnv.codeOwner.val::stack,
      write 32 0x23b872dd ++ write 32 s.executionEnv.source.val⟩ out := by
  have a := r.more (initSelector i ok height)
  have b := fetch a false (by rcases ok with rfl|rfl <;> rfl) (by omega)
  have c := b.more (initSource i _ ok height)
  exact fetch c true (by rcases ok with rfl|rfl <;> rfl) (by omega)

end FormalEVM.Bridge.ERC20.Pool

import TokenPass
import FormalEVM.V1.Memory

/-! The pure intervals between successful transferFrom and the next GAS.
    Alignment of memory writes is checked independently in EVMLean. -/
namespace FormalEVM.Bridge.ERC20.Pool
open Ethereum (State UInt256 AccountAddress)
open Ethereum.EVM (memoryExpansionCost)
open FormalEVM.EVM
open FormalEVM.V1 (Packet)
open Slots (expansion memAdvance Mbound Mwords writeBytes)
open FormalEVM.Bridge.Pure (Transition)
open Pure.Client (Span)
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

variable {pc off v fee : Nat} {st : List Nat} {m m' : Bytes} {i : Input}

theorem putWord (hit : V1.code[pc]? = some 0x52) (height : st.length ≤ 1024)
    (limit : m.length ≤ 2^32) (endAt : off+32 ≤ 2^32)
    (cost : 3+expand m off 32 = fee) (out : put m off (write 32 v) = m') :
    Transition V1.code i ⟨pc,off::v::st,m⟩ fee ⟨pc+1,st,m'⟩ := by
  subst fee m'
  intro s ready
  obtain ⟨pos,stack,mem⟩ := Frame.mk.inj ready.projected
  obtain ⟨a,u,ha,whereAt,u⟩ := Pure.map_cons stack
  obtain ⟨b,t,hb,val,rest⟩ := Pure.map_cons u
  rw [hb] at ha
  subst off v
  have active : s.machineState.activeWords.toNat = words m.length := ready.active
  have price : memoryExpansionCost s .MSTORE = expand m a.toNat 32 := by
    unfold memoryExpansionCost
    simp only [memoryExpansionCost.μᵢ',ha]
    exact expansion active limit (Word.fits _) (by decide)
  let x := memAdvance s (3+expand m a.toNat 32) t
    (b.toByteArray.write 0 s.machineState.memory a.toNat 32) a.toNat 32
  have atPc : (image s)[(frame s).pc]? = some 0x52 := by
    rw [ready.installed,ready.projected]; exact hit
  have next : ((frame s).pc+1) < modulus := Pure.pcSmall (by rw [ready.installed]; exact ready.size) atPc
  refine ⟨x,?_,⟨ready.installed,ready.args,?_,?_,ready.size,ready.bound⟩,
    Ethereum.Sat256.subNat_toNat _ _,rfl,rfl,rfl⟩
  · rw [refStep,Ethereum.EVM.step_mstore s (by unfold Ethereum.EVM.decode; rw [lookup atPc]; rfl),ha]
    have len : ¬ (a::b::t).length - 2 + 0 > 1024 := by
      rw [← rest,List.length_map] at height; simp only [List.length_cons]; omega
    dsimp only
    rw [price,ite_eq_right len,Ethereum.Sat256.subNat_toNat,Ethereum.Sat256.subNat_subNat,
      Nat.add_comm (expand m a.toNat 32),Slots.twoFees]
    rfl
  · have sz : b.toByteArray.size - 0 = 32 := by
      rw [Nat.sub_zero,←ByteArray.length_toList,Pure.written,write_length]
    change s.machineState.pc.toNat+1 < modulus at next
    rw [pos] at next
    simp only [frame,x,memAdvance,advance,Word.add,show (⟨1⟩ : UInt256).toNat = 1 from rfl,
      Nat.mod_eq_of_lt next,pos,rest,writeBytes _ _ _ sz (by decide),List.drop_zero,Pure.written,mem]
  · change (UInt256.ofNat (Ethereum.MachineState.M s.machineState.activeWords.toNat a.toNat 32)).toNat =
      words (put m a.toNat (write 32 b.toNat)).length
    rw [active,UInt256.toNat_ofNat_of_lt (Mbound limit (Word.fits _) (by decide)),
      Slots.putLength (by simp),write_length,Mwords (by decide)]

theorem push1 (hit : V1.code[pc]? = some 0x60)
    (arg : EVM.read 1 (V1.code.drop (pc+1)) = v)
    (fits : pc+2 ≤ V1.code.length) (height : st.length+1 ≤ 1024) :
    Transition V1.code i ⟨pc,st,m⟩ 3 ⟨pc+2,v::st,m⟩ := by
  subst v
  exact Pure.push 96 .PUSH1 1 hit rfl rfl (by decide) (by decide) fits
    (by unfold EVM.step; rw [hit]; rfl) height

theorem push4 (hit : V1.code[pc]? = some 0x63)
    (arg : EVM.read 4 (V1.code.drop (pc+1)) = v)
    (fits : pc+5 ≤ V1.code.length) (height : st.length+1 ≤ 1024) :
    Transition V1.code i ⟨pc,st,m⟩ 3 ⟨pc+5,v::st,m⟩ := by
  subst v
  exact Pure.push 99 .PUSH4 4 hit rfl rfl (by decide) (by decide) fits
    (by unfold EVM.step; rw [hit]; rfl) height

end FormalEVM.Bridge.ERC20.Pool

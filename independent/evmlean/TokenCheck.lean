import Span
import TokenSite
import Inputs
import Output
import Scan
import FormalEVM.Proof.Arithmetic

/-! Validation of a token's response. The EVMLean continuation checks
    status, RETURNDATASIZE and the first word of memory before resuming. -/
namespace FormalEVM.Bridge.ERC20.Pool
open Ethereum (State UInt256 AccountAddress)
open Ethereum.EVM (memoryExpansionCost)
open FormalEVM.EVM
open FormalEVM.V1 (Packet)
open FormalEVM.Bridge.Pure (Transition)
open Pure.Client (Span)
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

variable {s : State} {p : Packet} {coin other : AccountAddress} {tail : List UInt256}
  {pc n status : Nat} {st : List Nat} {m : Bytes} {i : Input}

/-- All GAS → CALL sites share exactly these 15 subsequent bytes. -/
structure Check (pc : Nat) : Prop where
  fits : pc+15 ≤ V1.code.length
  bad : V1.code[pc]? = some 0x15
  push32 : V1.code[pc+1]? = some 0x60
  threshold : EVM.read 1 (V1.code.drop (pc+2)) = 32
  size : V1.code[pc+3]? = some 0x3d
  lt : V1.code[pc+4]? = some 0x10
  combine : V1.code[pc+5]? = some 0x17
  zero : V1.code[pc+6]? = some 0x5f
  load : V1.code[pc+7]? = some 0x51
  push1 : V1.code[pc+8]? = some 0x60
  one : EVM.read 1 (V1.code.drop (pc+9)) = 1
  neq : V1.code[pc+10]? = some 0x18
  any : V1.code[pc+11]? = some 0x17
  push58 : V1.code[pc+12]? = some 0x60
  reject : EVM.read 1 (V1.code.drop (pc+13)) = 58
  branch : V1.code[pc+14]? = some 0x57

theorem Ready.check (h : Ready s p coin other tail) : Check (s.machineState.pc.toNat+2) := by
  have r := h.route
  generalize s.machineState.pc.toNat = x at r ⊢
  generalize p.collect = b at r
  cases r <;> constructor <;> first | rfl | decide +kernel

private theorem valid : Pure.Destination V1.code 58 := by
  constructor
  · rw [V1.destinations]; decide
  · rw [Slots.scanEq]; decide +kernel

private theorem mload (hit : V1.code[pc]? = some 0x51) (width : m.length = 128)
    (height : st.length+1 ≤ 1024) :
    Transition V1.code i ⟨pc,0::st,m⟩ 3 ⟨pc+1,EVM.read 32 m::st,m⟩ := by
  intro s ready
  obtain ⟨pos,stack,mem⟩ := Frame.mk.inj ready.projected
  obtain ⟨a,t,ha,off,rest⟩ := Pure.map_cons stack
  have op : (image s)[(frame s).pc]? = some 0x51 := by
    rw [ready.installed,ready.projected]; exact hit
  have small := Pure.pcSmall (by rw [ready.installed]; exact ready.size) op
  have active : s.machineState.activeWords = ⟨4⟩ := by
    have h := ready.active
    change s.machineState.activeWords.toNat = words m.length at h
    rw [width] at h
    exact (Word.eq_nat _ _).mpr h
  have expanded : UInt256.ofNat (Ethereum.MachineState.M
      s.machineState.activeWords.toNat a.toNat 32) = s.machineState.activeWords := by
    rw [active,off]; rfl
  have fee : memoryExpansionCost s .MLOAD = 0 := by
    unfold memoryExpansionCost
    simp only [memoryExpansionCost.μᵢ',ha]
    change Ethereum.EVM.Cₘ (.ofNat (Ethereum.MachineState.M _ a.toNat 32)) - _ = _
    rw [expanded,Nat.sub_self]
  let word := Ethereum.uInt256OfByteArray (s.machineState.memory.readWithPadding a.toNat 32)
  have wordEq : word.toNat = EVM.read 32 m := by
    rw [←mem]
    simpa only [word,off,List.drop_zero] using
      Pure.decoded (Nat.le_refl 32) (Pure.padded s.machineState.memory a.toNat 32)
  apply Pure.throughAdvance (b:=⟨pc+1,EVM.read 32 m::st,m⟩) (st:=word::t) ready height small
  · simp only [pos,mem,List.map_cons,rest,wordEq]
  · rw [refStep,Ethereum.EVM.step_mload s (by unfold Ethereum.EVM.decode; rw [lookup op]; rfl),ha]
    have valid : ¬ a.toNat ≥ s.machineState.memory.size := by
      rw [off,← ByteArray.length_toList,mem,width]; decide
    simp only [fee,Nat.not_lt_zero,↓reduceIte,Ethereum.Sat256.subNat_zero,
      expanded,ite_eq_right valid,Ethereum.fromByteArrayBigEndian_eq]
    rfl

private theorem push (hit : V1.code[pc]? = some 0x60) (arg : EVM.read 1 (V1.code.drop (pc+1)) = n)
    (fits : pc+2 ≤ V1.code.length) (height : st.length+1 ≤ 1024) :
    Transition V1.code i ⟨pc,st,m⟩ 3 ⟨pc+2,n::st,m⟩ := by
  subst n
  exact Pure.push 96 .PUSH1 1 hit rfl rfl (by decide) (by decide) fits
    (by unfold EVM.step; rw [hit]; rfl) height

def Accept (status size : Nat) (m : Bytes) : Prop :=
  status ≠ 0 ∧ 32 ≤ size ∧ EVM.read 32 m = 1

instance (status size : Nat) (m : Bytes) : Decidable (Accept status size m) := by
  unfold Accept; infer_instance

theorem Check.suffix (c : Check pc) (width : m.length = 128) (height : st.length ≤ 6) :
    Span V1.code i ⟨pc+4,n::32::flag (status = 0)::st,m⟩ 33
      ⟨if Accept status n m then pc+15 else 58,st,m⟩ := by
  let bad := flag (status = 0)
  let short := flag (n < 32)
  let fail := short ||| bad
  let neq := 1 ^^^ EVM.read 32 m
  have eq : neq ||| fail = 0 ↔ Accept status n m := by
    rw [Nat.or_eq_zero_iff]
    have zero : ∀ (q : Prop) [Decidable q], flag q = 0 ↔ ¬ q := by
      intro q inst
      by_cases h : q <;> simp only [flag,h,↓reduceIte,not_true_eq_false,not_false_eq_true,Nat.one_ne_zero]
    simp only [neq,fail,Nat.or_eq_zero_iff,Proof.xor_zero,short,bad,zero,Accept, Nat.not_lt]
    exact ⟨fun h => ⟨h.2.2,h.2.1,h.1.symm⟩,fun h => ⟨h.2.2.symm,h.2.1,h.1⟩⟩
  have bound := c.fits
  refine Span.first (fee:=3) (b:=⟨pc+5,short::bad::st,m⟩)
    (Pure.simple .lt c.lt (by simp) (by unfold EVM.step; rw [c.lt]; rfl)
      (by simp; omega)) (by decide) ?_
  refine Span.first (fee:=3) (b:=⟨pc+6,fail::st,m⟩)
    (Pure.simple .bor c.combine (by simp) (by unfold EVM.step; rw [c.combine]; rfl)
      (by simp; omega)) (by decide) ?_
  refine Span.first (fee:=2) (b:=⟨pc+7,0::fail::st,m⟩)
    (Pure.simple .push0 c.zero (by simp) (by unfold EVM.step; rw [c.zero]; rfl)
      (by simp; omega)) (by decide) ?_
  refine Span.first (fee:=3) (b:=⟨pc+8,EVM.read 32 m::fail::st,m⟩)
    (mload c.load width (by simp; omega)) (by decide) ?_
  refine Span.first (fee:=3) (b:=⟨pc+10,1::EVM.read 32 m::fail::st,m⟩)
    (push c.push1 c.one (by omega) (by simp; omega)) (by decide) ?_
  refine Span.first (fee:=3) (b:=⟨pc+11,neq::fail::st,m⟩)
    (Pure.simple .bxor c.neq (by simp) (by unfold EVM.step; rw [c.neq]; rfl)
      (by simp; omega)) (by decide) ?_
  refine Span.first (fee:=3) (b:=⟨pc+12,(neq ||| fail)::st,m⟩)
    (Pure.simple .bor c.any (by simp) (by unfold EVM.step; rw [c.any]; rfl)
      (by simp; omega)) (by decide) ?_
  refine Span.first (fee:=3) (b:=⟨pc+14,58::(neq ||| fail)::st,m⟩)
    (push c.push58 c.reject (by omega) (by simp; omega)) (by decide) ?_
  simp only [← eq]
  exact .first (fee:=10) (Pure.branchTransition c.branch valid (by omega)) (by decide) (.refl _)

end FormalEVM.Bridge.ERC20.Pool

import Static

/-! The concrete STATICCALL convention used by library clients. EVMLean runs
    the nested bytecode, debits gas, updates memory, warms the account and
    pushes the status flag. No premise about the child's success is needed. -/
namespace FormalEVM.Bridge.Pure.Static
open Ethereum (UInt256 State AccountAddress)
open Ethereum.EVM (Ccall Ccallgas Cgascap Cextra Caccess memoryExpansionCost)
open FormalEVM.EVM

structure Ready (s : State) (w : UInt256) : Prop where
  op : (image s)[(frame s).pc]? = some 0xfa
  stack : s.machineState.stack = [s.machineState.gasAvailable.toUInt256, w,
    ⟨0⟩, ⟨68⟩, ⟨0⟩, ⟨32⟩]
  active : s.machineState.activeWords = ⟨3⟩

def price (s : State) (a : AccountAddress) : Nat :=
  if s.substate.accessedAccounts.contains a then 100 else 2600

def grant (s : State) (a : AccountAddress) : Nat :=
  let left := gas s - price s a
  left - left / 64

def args (s : State) : Input := ⟨slice s.machineState.memory.data.toList 0 68, 0⟩

structure Response where
  spent : Nat
  success : Bool
  output : Bytes

def reply (depth budget : Nat) (b : Bill) : Response :=
  if depth = 1024 then ⟨0, false, []⟩
  else if budget < b.cost then ⟨budget, false, []⟩
  else ⟨b.cost, !b.reverted, b.data⟩

def after (s : State) (a : AccountAddress) (b : Bill) : State :=
  let r := reply s.executionEnv.depth.val (grant s a) b
  let out := packed r.output
  let n := min (⟨32⟩ : UInt256) (UInt256.ofNat out.size)
  { s with
    substate := s.substate.addAccessedAccount a
    machineState.stack := [if r.success then ⟨1⟩ else ⟨0⟩]
    machineState.pc := s.machineState.pc + ⟨1⟩
    machineState.memory := out.write 0 s.machineState.memory 0 n.toNat
    machineState.returnData := out
    machineState.gasAvailable := s.machineState.gasAvailable.subNat (price s a + r.spent)
    machineState.execLength := s.machineState.execLength + 1 }

variable {s : State} {w : UInt256} {a : AccountAddress} {code : Bytes} {quote : Input → Bill}

private theorem noExpansion (h : Ready s w) : memoryExpansionCost s .STATICCALL = 0 := by
  unfold memoryExpansionCost
  simp only [memoryExpansionCost.μᵢ', h.stack, h.active]
  change Ethereum.EVM.Cₘ (.ofNat
    (Ethereum.MachineState.M (Ethereum.MachineState.M 3 0 68) 0 32)) - Ethereum.EVM.Cₘ ⟨3⟩ = 0
  decide

private theorem extra (s : State) (a : AccountAddress) :
    Cextra .cancun a a ⟨0⟩ s.accountMap s.substate = price s a := by
  have c : Ethereum.EVM.Cnew a ⟨0⟩ s.accountMap = 0 := by
    simp [Ethereum.EVM.Cnew]
  rw [Cextra, c]
  rfl

theorem bounded (s : State) (a : AccountAddress) :
    grant s a ≤ gas s - price s a := Nat.sub_le _ _

theorem fits (s : State) (a : AccountAddress) : grant s a < modulus :=
  Nat.lt_of_le_of_lt ((bounded s a).trans (Nat.sub_le _ _)) s.machineState.gasAvailable.isLt

private theorem cap (μ : Ethereum.MachineState) (g : μ.gasAvailable = s.machineState.gasAvailable)
    (funded : price s a ≤ gas s) :
    Cgascap .cancun a a ⟨0⟩ s.machineState.gasAvailable.toUInt256 s.accountMap μ s.substate =
      grant s a := by
  rw [Cgascap, extra, g, ite_eq_left (show s.machineState.gasAvailable.toNat ≥ price s a from funded), Ethereum.Sat256.subNat_toNat]
  exact Nat.min_eq_left ((bounded s a).trans (Nat.sub_le _ _))

private theorem low (h : gas s < price s a) :
    s.machineState.gasAvailable.toNat <
      Ccall .cancun a a ⟨0⟩ s.machineState.gasAvailable.toUInt256
        s.accountMap s.machineState s.substate := by
  rw [Ccall, extra]
  exact Nat.lt_of_lt_of_le h (Nat.le_add_left _ _)

private theorem cost (h : price s a ≤ gas s) :
    Ccall .cancun a a ⟨0⟩ s.machineState.gasAvailable.toUInt256
      s.accountMap s.machineState s.substate = grant s a + price s a := by
  rw [Ccall, cap _ rfl h, extra]

private theorem callGas (h : price s a ≤ gas s) :
    Ccallgas .cancun a a ⟨0⟩ s.machineState.gasAvailable.toUInt256 s.accountMap
      {s.machineState with execLength := s.machineState.execLength + 1} s.substate = grant s a := by
  rw [Ccallgas, ite_eq_left rfl]
  exact cap _ rfl h

private theorem zeroLE (v : UInt256) : (⟨0⟩ : UInt256) ≤ v := Nat.zero_le _
private theorem noNegative (v : UInt256) : ¬(⟨0⟩ : UInt256) > v := Nat.not_lt_zero _

private theorem message (lib : Implements code quote) (h : Installed s.accountMap a code) :
    Ethereum.EVM.Θ .cancun s.accountMap (s.substate.addAccessedAccount a)
      (AccountAddress.ofUInt256 (.ofNat s.executionEnv.codeOwner)) a
      (Ethereum.toExecute .cancun s.accountMap a) (.ofNat (grant s a)) ⟨0⟩ ⟨0⟩
      (s.machineState.memory.readWithPadding 0 68) (s.executionEnv.depth + 1)
      s.executionEnv.block s.executionEnv.tx false =
    messageExit s.accountMap (s.substate.addAccessedAccount a) (grant s a) (quote (args s)) := by
  have small : (s.machineState.memory.readWithPadding 0 68).data.toList.length < modulus := by
    rw [padded]
    simp [slice, modulus]
  rw [lib.message h _ _ _ _ small, UInt256.toNat_ofNat_of_lt (fits _ _), padded]
  rfl

private theorem touched (s : State) (a : AccountAddress) :
    Ethereum.EVM.callSubstate .cancun s.accountMap a s.substate =
      s.substate.addAccessedAccount a := rfl

private theorem three (h : Ready s w) :
    (UInt256.ofNat (Ethereum.MachineState.M
      (Ethereum.MachineState.M s.machineState.activeWords.toNat 0 68) 0 32)) =
        s.machineState.activeWords := by
  rw [h.active]
  decide

set_option maxHeartbeats 2000000 in
theorem step (lib : Implements code quote) (installed : Installed s.accountMap a code)
    (h : Ready s w) (addr : AccountAddress.ofUInt256 w = a) :
    refStep s = if gas s < price s a then .error .OutOfGass
      else .ok (after s a (quote (args s)), .none) := by
  rw [refStep,Ethereum.EVM.step_staticcall s (by unfold Ethereum.EVM.decode; rw [lookup h.op]; rfl),
    h.stack]
  simp only [noExpansion h, Nat.not_lt_zero, ↓reduceIte, Ethereum.Sat256.subNat_zero, addr]
  by_cases lack : gas s < price s a
  · simp only [low lack,lack,↓reduceIte]
  have enough := Nat.le_of_not_lt lack
  have full : ¬s.machineState.gasAvailable.toNat < grant s a + price s a :=
    Nat.not_lt_of_ge (Nat.add_le_of_le_sub enough (bounded s a))
  simp only [lack, cost enough, full, ↓reduceIte, callGas enough]
  simp only [List.length_cons, List.length_nil, ↓reduceIte,
    show ¬ (0+1+1+1+1+1+1 : Nat) - 6 + 1 > 1024 from by decide,
    noNegative, zeroLE, true_and, decide_false, Bool.or_false, touched,
    Word.z_nat, show (⟨68⟩ : UInt256).toNat = 68 from rfl,
    show (⟨32⟩ : UInt256).toNat = 32 from rfl, three h, message lib installed]
  by_cases depth : s.executionEnv.depth < 1024
  · have ne : (s.executionEnv.depth == 1024) = false := beq_eq_false_iff_ne.mpr
      (ne_of_lt depth)
    have unlocked : s.executionEnv.depth.val ≠ 1024 :=
      fun eq => ne_of_lt depth (Fin.ext eq)
    simp only [depth, ne, Bool.or_false, ↓reduceIte, after, reply, unlocked, messageExit]
    by_cases short : grant s a < (quote (args s)).cost
    · simp only [short, ↓reduceIte, Word.z_nat, Nat.sub_zero, Nat.add_comm (grant s a)]
      rfl
    · have less : grant s a - (quote (args s)).cost < modulus :=
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) (fits _ _)
      have net : grant s a + price s a - (grant s a - (quote (args s)).cost) =
          price s a + (quote (args s)).cost := by omega
      simp only [short, ↓reduceIte, UInt256.toNat_ofNat_of_lt less, net]
      cases rev : (quote (args s)).reverted <;> rfl
  · have locked : s.executionEnv.depth.val = 1024 := by
      change ¬s.executionEnv.depth.val < 1024 at depth
      omega
    have refund : grant s a + price s a - grant s a = price s a := by omega
    simp only [depth, ↓reduceIte, after, reply, locked, UInt256.toNat_ofNat_of_lt (fits s a),
      refund, Nat.add_zero]
    rfl

end FormalEVM.Bridge.Pure.Static

import Pure

namespace FormalEVM.Bridge.Pure
open Ethereum (State UInt256)
open FormalEVM.EVM

inductive Reads : UInt8 → Nat → Prop where
  | value : Reads 0x34 0
  | load : Reads 0x35 1
  | size : Reads 0x36 0
  | codeSize : Reads 0x38 0
  | location : Reads 0x58 0

private theorem alignedRead {s : State} {op : UInt8} {n : Nat}
    (ok : Reads op n)
    (hit : (image s)[(frame s).pc]? = some op)
    (args : n ≤ (frame s).stack.length)
    (len : (input s).data.length < modulus)
    (size : (image s).length < modulus) :
    ∃ cost stack, Agree s (input s) cost stack := by
  have decode := lookup hit
  simp only [frame,List.length_map] at hit args
  cases ok with
  | value =>
    refine ⟨2,s.executionEnv.weiValue::s.machineState.stack,?_,?_⟩
    · unfold frame step; rw [hit]; rfl
    · rw [refStep,Ethereum.EVM.step_callvalue s (by unfold Ethereum.EVM.decode; rw [decode]; rfl)]
      rfl
  | size =>
    have bound : s.executionEnv.calldata.size < UInt256.size := by
      rw [← ByteArray.length_toList]; exact len
    refine ⟨2,UInt256.ofNat s.executionEnv.calldata.size::s.machineState.stack,?_,?_⟩
    · simp only [frame,input,List.map_cons,UInt256.toNat_ofNat_of_lt bound]
      unfold step; rw [hit]; rfl
    · rw [refStep,Ethereum.EVM.step_calldatasize s (by unfold Ethereum.EVM.decode; rw [decode]; rfl)]
      rfl
  | codeSize =>
    have bound : s.executionEnv.code.size < UInt256.size := by
      rw [← ByteArray.length_toList]; exact size
    refine ⟨2,UInt256.ofNat s.executionEnv.code.size::s.machineState.stack,?_,?_⟩
    · simp only [frame,List.map_cons,UInt256.toNat_ofNat_of_lt bound]
      unfold step; rw [hit]; unfold image; rw [ByteArray.length_toList]; rfl
    · rw [refStep,Ethereum.EVM.step_codesize s (by unfold Ethereum.EVM.decode; rw [decode]; rfl)]
      rfl
  | location =>
    refine ⟨2,s.machineState.pc::s.machineState.stack,?_,?_⟩
    · unfold frame step; rw [hit]; rfl
    · rw [refStep,Ethereum.EVM.step_pc s (by unfold Ethereum.EVM.decode; rw [decode]; rfl)]
      rfl
  | load =>
    cases stack : s.machineState.stack with
    | nil => rw [stack] at args; contradiction
    | cons a t =>
      refine ⟨3,Ethereum.uInt256OfByteArray (s.executionEnv.calldata.readBytes a.toNat 32)::t,?_,?_⟩
      · simp only [frame,stack,List.map_cons,decoded (Nat.le_refl _) (bytes _ _ _)]
        unfold step; rw [hit]; rfl
      · rw [refStep,Ethereum.EVM.step_calldataload s
          (by unfold Ethereum.EVM.decode; rw [decode]; rfl),stack]
        rfl

variable {code : Bytes} {i : Input} {a b : Frame} {fee pc : Nat} {st : List Nat} {m : Bytes}

theorem context {op : UInt8} {arity : Nat} (ok : Reads op arity)
    (hit : code[a.pc]? = some op) (args : arity ≤ a.stack.length)
    (edge : step code i a = .next fee b) (height : b.stack.length ≤ 1024) :
    Transition code i a fee b := by
  intro s ready
  rw [← ready.installed,← ready.projected] at hit edge
  rw [← ready.args] at edge
  rw [← ready.projected] at args
  have len := ready.bound
  have size := ready.size
  rw [← ready.args] at len
  rw [← ready.installed] at size
  obtain ⟨cost,stack,actual,external⟩ := alignedRead ok hit args len size
  rw [edge] at actual
  obtain ⟨rfl,project⟩ := Action.next.inj actual
  exact throughAdvance ready height (pcSmall size hit) project external

theorem push (op : UInt8) (p : Ethereum.Operation.POp) (n : Nat)
    (hit : code[pc]? = some op) (parse : Ethereum.EVM.parseInstr op = some (.Push p))
    (arg : Ethereum.EVM.argOnNBytesOfInstr (.Push p) = n)
    (nz : p ≠ .PUSH0) (len : 0 < n ∧ n ≤ 32) (fits : pc+1+n ≤ code.length)
    (_edge : step code i ⟨pc,st,m⟩ =
      .next 3 ⟨pc+1+n,FormalEVM.EVM.read n (code.drop (pc+1))::st,m⟩)
    (height : (FormalEVM.EVM.read n (code.drop (pc+1))::st).length ≤ 1024) :
    Transition code i ⟨pc,st,m⟩ 3
      ⟨pc+1+n,FormalEVM.EVM.read n (code.drop (pc+1))::st,m⟩ := by
  intro s ready
  obtain ⟨pos,stack,mem⟩ := Frame.mk.inj ready.projected
  have raw := lookup (s:=s) (op:=op) (by rw [ready.installed,ready.projected]; exact hit)
  let x := Ethereum.uInt256OfByteArray (s.executionEnv.code.readWithPadding (pc+1) n)
  have decode : Ethereum.EVM.decode s.executionEnv.code s.machineState.pc =
      some (.Push p,.some (x,n)) := by
    unfold Ethereum.EVM.decode
    rw [raw]
    simp only [bind,Option.bind,parse,arg,pos,beq_eq_false_iff_ne.mpr (Nat.ne_of_gt len.1)]
    rfl
  have word : x.toNat = FormalEVM.EVM.read n (code.drop (pc+1)) := by
    rw [← ready.installed]
    exact decoded len.2 (padded _ _ _)
  let t := {advance s 3 (x::s.machineState.stack) with
    machineState.pc := s.machineState.pc + UInt256.ofNat (n+1)}
  refine ⟨t,?_,⟨ready.installed,ready.args,?_,ready.active,ready.size,ready.bound⟩,
    Ethereum.Sat256.subNat_toNat _ _,rfl,rfl,rfl⟩
  · rw [refStep,Ethereum.EVM.step_push s p x n nz decode]
    have small : ¬ s.machineState.stack.length - 0 + 1 > 1024 := by
      rw [← stack, List.length_cons,List.length_map] at height
      omega
    rw [ite_eq_right small]
    rfl
  · have small : pc+(n+1) < modulus := by
      rw [Nat.add_comm n, ← Nat.add_assoc]; exact lt_of_le_of_lt fits ready.size
    have lim : n+1 < UInt256.size := by
      have : 33 < UInt256.size := by decide
      omega
    simp only [frame,t,advance,Word.add,pos,UInt256.toNat_ofNat_of_lt lim,Nat.mod_eq_of_lt small,
      List.map_cons,word,stack,mem]
    rw [Nat.add_comm n, ← Nat.add_assoc]


end FormalEVM.Bridge.Pure

import TokenCheck

namespace FormalEVM.Bridge.ERC20.Pool
open Ethereum (State UInt256 AccountAddress)
open FormalEVM.EVM
open FormalEVM.V1 (Packet)
open Pure.Client (Span)
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {s : State} {p : Packet} {coin other : AccountAddress} {tail : List UInt256}
  {pc n status : Nat} {st : List Nat} {m : Bytes} {i : Input}

private theorem single {s t : State} {fee : Nat}
    (h : refStep s = if gas s < fee then .error .OutOfGass else .ok (t,.none))
    (same : t.executionEnv = s.executionEnv) (fuel : Nat) :
    reference s (fuel+1) =
      if gas s < fee then .error .OutOfGass else reference t fuel := by
  split
  next low =>
    rw [ite_eq_left low] at h
    exact Pure.Client.fail h
  next high =>
    rw [ite_eq_right high] at h
    exact Pure.Client.resume h same

/-- First three opcodes. The RETURN data from the actual child is read by
    RETURNDATASIZE before continuing through the pure part of the check. -/
theorem Check.front (c : Check pc)
    (ready : Pure.Ready V1.code i ⟨pc,status::st,m⟩ s)
    (height : st.length ≤ 6) :
    ∃ t, Pure.Ready V1.code i
      ⟨pc+4,(UInt256.ofNat s.machineState.returnData.size).toNat::32::flag (status = 0)::st,m⟩ t ∧
      Pure.Untouched s t ∧ gas t = gas s-8 ∧
      ∀ fuel, reference s (fuel+3) =
        if gas s < 8 then .error .OutOfGass else reference t fuel := by
  obtain ⟨pos,stack,mem⟩ := Frame.mk.inj ready.projected
  obtain ⟨a,t,ha,value,rest⟩ := Pure.map_cons stack
  have len : t.length ≤ 6 := by rw [←rest,List.length_map] at height; exact height
  have hit : (image s)[(frame s).pc]? = some 0x15 := by
    rw [ready.installed,ready.projected]; exact c.bad
  let x := advance s 3 (UInt256.isZero a::t)
  have first : refStep s = if gas s < 3 then .error .OutOfGass else .ok (x,.none) := by
    rw [refStep,Ethereum.EVM.step_iszero s (by unfold Ethereum.EVM.decode; rw [lookup hit]; rfl),ha]
    have bound : ¬ (a::t).length - 1 + 1 > 1024 := by simp; omega
    dsimp only
    rw [ite_eq_right bound]
    rfl
  have fit : pc+4 < modulus := by
    have := ready.size
    have := c.fits
    omega
  have px : x.machineState.pc.toNat = pc+1 := by
    simp only [x,advance,Word.add,pos,show (⟨1⟩ : UInt256).toNat = 1 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  let w := Ethereum.uInt256OfByteArray (x.executionEnv.code.readWithPadding (pc+2) 1)
  have vw : w.toNat = 32 := by
    have img : x.executionEnv.code.data.toList = V1.code := ready.installed
    exact (Pure.decoded (by decide : 1 ≤ 32)
      (Pure.padded x.executionEnv.code (pc+2) 1)).trans (by rw [img,c.threshold])
  let y := {advance x 3 (w::x.machineState.stack) with
    machineState.pc := x.machineState.pc + UInt256.ofNat 2}
  have second : refStep x = if gas x < 3 then .error .OutOfGass else .ok (y,.none) := by
    have hit : (image x)[(frame x).pc]? = some 0x60 := by
      change (image s)[x.machineState.pc.toNat]? = some 0x60
      rw [ready.installed,px,c.push32]
    rw [refStep,Ethereum.EVM.step_push1 x w (by
      unfold Ethereum.EVM.decode; rw [lookup hit,px]; rfl)]
    have bound : ¬ x.machineState.stack.length - 0 + 1 > 1024 := by
      simp only [x,advance,List.length_cons]; omega
    rw [ite_eq_right bound]
    rfl
  have py : y.machineState.pc.toNat = pc+3 := by
    change (x.machineState.pc + UInt256.ofNat 2).toNat = _
    rw [Word.add,px,UInt256.toNat_ofNat_of_lt (by decide),Nat.mod_eq_of_lt (by omega)]
  let z := advance y 2 (UInt256.ofNat y.machineState.returnData.size::y.machineState.stack)
  have third : refStep y = if gas y < 2 then .error .OutOfGass else .ok (z,.none) := by
    have hit : (image y)[(frame y).pc]? = some 0x3d := by
      change (image s)[y.machineState.pc.toNat]? = some 0x3d
      rw [ready.installed,py,c.size]
    rw [refStep,Ethereum.EVM.step_returndatasize y (by unfold Ethereum.EVM.decode; rw [lookup hit]; rfl)]
    have bound : ¬ y.machineState.stack.length - 0 + 1 > 1024 := by
      simp only [x,y,advance,List.length_cons]; omega
    rw [ite_eq_right bound]
    rfl
  have pz : z.machineState.pc.toNat = pc+4 := by
    change (y.machineState.pc + ⟨1⟩).toNat = _
    rw [Word.add,py,show (⟨1⟩ : UInt256).toNat = 1 from rfl,Nat.mod_eq_of_lt (by omega)]
  have gx : gas x = gas s-3 := Ethereum.Sat256.subNat_toNat _ _
  have gy : gas y = gas x-3 := Ethereum.Sat256.subNat_toNat _ _
  have gz : gas z = gas y-2 := Ethereum.Sat256.subNat_toNat _ _
  refine ⟨z,⟨ready.installed,ready.args,?_,ready.active,ready.size,ready.bound⟩,
    ⟨rfl,rfl,rfl⟩,by omega,?_⟩
  · unfold frame
    rw [pz]
    change Frame.mk _ ((UInt256.ofNat s.machineState.returnData.size::w::UInt256.isZero a::t).map
      UInt256.toNat) s.machineState.memory.data.toList = _
    simp only [List.map_cons,rest,vw,Word.zero,value,mem]
  · intro fuel
    rw [single first rfl (fuel+2), single second rfl (fuel+1), single third rfl fuel]
    split_ifs <;> first | rfl | omega

theorem rollback (height : st.length ≤ 1022) :
    Span V1.code i ⟨58,st,m⟩ 5 ⟨61,0::0::st,m⟩ := by
  refine Span.first (fee:=1) (b:=⟨59,st,m⟩)
    (Pure.simple .jumpdest rfl (by simp) rfl (by simp; omega)) (by decide) ?_
  refine Span.first (fee:=2) (b:=⟨60,0::st,m⟩)
    (Pure.simple .push0 rfl (by simp) rfl (by simp; omega)) (by decide) ?_
  refine Span.first (fee:=2) (b:=⟨61,0::0::st,m⟩)
    (Pure.simple .push0 rfl (by simp) rfl (by simp; omega)) (by decide) ?_
  exact .refl _

abbrev Result := Except Ethereum.EVM.ExecutionException (Ethereum.ExecutionResult State)

/-- Success resumes the pool at the next instruction with exactly the
    original stack tail, CALL output memory and post-child journal. Failure
    unconditionally exits the parent without a publishable state. -/
def Gate (s : State) (i : Input) (pc status : Nat) (st : List Nat) (m : Bytes)
    (out : Result) : Prop :=
  if Accept status (UInt256.ofNat s.machineState.returnData.size).toNat m then
    if gas s < 41 then out = .error .OutOfGass
    else ∃ t fuel, Pure.Ready V1.code i ⟨pc+15,st,m⟩ t ∧ Pure.Untouched s t ∧
      gas t = gas s-41 ∧ gas t < fuel ∧ out = reference t fuel
  else if gas s < 46 then out = .error .OutOfGass
    else ∃ g : UInt256, out = .ok (.revert g .empty) ∧ g.toNat = gas s-46

theorem Check.run (c : Check pc) (ready : Pure.Ready V1.code i ⟨pc,status::st,m⟩ s)
    (height : st.length ≤ 6) (width : m.length = 128)
    (fuel : Nat) (budget : gas s < fuel) :
    Gate s i pc status st m (reference s (fuel+3)) := by
  obtain ⟨t,after,clean,left,exec⟩ := c.front ready height
  rw [exec,Gate]
  by_cases low : gas s < 8
  · simp only [ite_eq_left low,ite_eq_left (show gas s < 41 by omega),
      ite_eq_left (show gas s < 46 by omega),ite_self]
  rw [ite_eq_right low]
  have tail := (c.suffix width height).run after (by omega : gas t < fuel)
  by_cases short : gas s < 41
  · rw [ite_eq_left (show gas t < 33 by omega)] at tail
    simp only [ite_eq_left short,ite_eq_left (show gas s < 46 by omega),ite_self,tail]
  rw [ite_eq_right (show ¬gas t < 33 by omega)] at tail
  obtain ⟨u,n,landed,same,spent,depth,run⟩ := tail
  split
  next good =>
    rw [ite_eq_left good] at landed
    exact ⟨u,n,landed,⟨same.accounts.trans clean.accounts,same.substate.trans clean.substate,
      same.env.trans clean.env⟩,by omega,depth,run⟩
  next bad =>
    rw [ite_eq_right bad] at landed
    rw [run]
    have endPath := (rollback (by omega : st.length ≤ 1022)).run landed depth
    split
    next low => rwa [ite_eq_left (show gas u < 5 by omega)] at endPath
    next enough =>
      rw [ite_eq_right (show ¬gas u < 5 by omega)] at endPath
      obtain ⟨v,(_|k),final,_,remaining,bound,q⟩ := endPath
      · omega
      obtain ⟨g,b,e,d,r⟩ := Pure.terminal (fuel:=k) true rfl final (Nat.zero_le _) (by omega)
      have empty : b = .empty := ByteArray.eq_of_toList_eq (by simpa [slice] using d)
      rw [q,e,empty]
      exact ⟨g,rfl,by omega⟩

end FormalEVM.Bridge.ERC20.Pool

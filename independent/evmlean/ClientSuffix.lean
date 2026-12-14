import ClientGate

namespace FormalEVM.Bridge.Pure.Client
open Ethereum (State UInt256)
open FormalEVM.EVM FormalEVM.Proof LibraryClient
open FormalEVM.World (Address)
set_option maxHeartbeats 1000000
set_option maxRecDepth 9000

variable {sig : Nat} {a : Address} {i : Input} {s t : State} {fuel : Nat} {m : Bytes}
  {j : World.Execution.State}

theorem deny : Span (runtime sig a) i ⟨58,[],m⟩ 5 ⟨61,[0,0],m⟩ := by
  refine Span.first (fee:=1) (b:=⟨59,[],m⟩) (simple .jumpdest rfl (by simp) rfl (by simp)) (by simp) ?_
  refine Span.first (fee:=2) (b:=⟨60,[0],m⟩) (simple .push0 rfl (by simp) rfl (by simp)) (by simp) ?_
  refine Span.first (fee:=2) (b:=⟨61,[0,0],m⟩) (simple .push0 rfl (by simp) rfl (by simp)) (by simp) ?_
  exact .refl _

theorem reject : Span (runtime sig a) i ⟨55,[0],m⟩ 18 ⟨61,[0,0],m⟩ := by
  refine Span.first (fee:=3) (b:=⟨57,[62,0],m⟩) (imm rfl rfl (by simp) (by simp)) (by simp) ?_
  exact .first (fee:=10) (branchTransition rfl goodDest (by simp)) (by decide) deny

theorem accept : Span (runtime sig a) i ⟨55,[1],m⟩ 19 ⟨66,[0,32],m⟩ := by
  refine Span.first (fee:=3) (b:=⟨57,[62,1],m⟩) (imm rfl rfl (by simp) (by simp)) (by simp) ?_
  refine Span.first (fee:=10) (b:=⟨62,[],m⟩) (branchTransition rfl goodDest (by simp)) (by decide) ?_
  refine Span.first (fee:=1) (b:=⟨63,[],m⟩) (simple .jumpdest rfl (by simp) rfl (by simp)) (by simp) ?_
  refine Span.first (fee:=3) (b:=⟨65,[32],m⟩) (imm rfl rfl (by simp) (by simp)) (by simp) ?_
  refine Span.first (fee:=2) (b:=⟨66,[0,32],m⟩) (simple .push0 rfl (by simp) rfl (by simp)) (by simp) ?_
  exact .refl _

/-- Terminal effects compared at the frame boundary. Only a successful client
    can publish the warm access. No unsupported instruction may count as OOG. -/
def Reported (s : State) (j : World.Execution.State) (a : Address) (r : World.Execution.Outcome)
    (out : Except Ethereum.EVM.ExecutionException (Ethereum.ExecutionResult State)) : Prop :=
  match r.exit with
  | .exception => out = .error .OutOfGass ∧ r.pending = j ∧ r.gasLeft = 0
  | .refused => False
  | .returned data => r.pending = j.touch a ∧
      ∃ t bytes, out = .ok (.success t bytes) ∧ bytes.data.toList = data ∧ gas t = r.gasLeft ∧
        t.accountMap = s.accountMap ∧ t.substate = s.substate.addAccessedAccount a ∧
        t.executionEnv = s.executionEnv
  | .reverted data => r.pending = j ∧ ∃ g bytes, out = .ok (.revert g bytes) ∧
      bytes.data.toList = data ∧ g.toNat = r.gasLeft

theorem refused {cpu : Frame} {cost : Nat}
    (p : Span (runtime sig a) i cpu cost ⟨61,[0,0],m⟩)
    (ready : Ready (runtime sig a) i cpu t) (budget : gas t < fuel) (entry : State)
    (obs : List World.Execution.Observation) :
    Reported entry j a (refuse j (gas t) cost obs) (reference t fuel) := by
  have path := p.run ready budget
  unfold refuse
  split
  next low =>
    rw [ite_eq_left low] at path
    exact ⟨path,rfl,rfl⟩
  next high =>
    rw [ite_eq_right high] at path
    obtain ⟨u,(_|n),endState,_,remaining,depth,executed⟩ := path
    · omega
    rw [executed]
    have stop := terminal (fuel:=n) true rfl endState (Nat.zero_le _) (by decide)
    obtain ⟨g,bytes,h,out,left⟩ := stop
    exact ⟨rfl,g,bytes,h,by simpa [slice] using out,left.trans remaining⟩

theorem finished {b : Bool} {data : Bytes} (ready :
    Ready (runtime sig a) i ⟨55,[if b then 1 else 0],m⟩ t)
    (budget : gas t < fuel) (obs : List World.Execution.Observation)
    (accounts : t.accountMap = s.accountMap) (env : t.executionEnv = s.executionEnv)
    (substate : t.substate = s.substate.addAccessedAccount a)
    (read : b = true → 32 ≤ m.length ∧ slice m 0 32 = data) :
    Reported s j a (finish j (j.touch a) (gas t) b data obs) (reference t fuel) := by
  cases b
  · exact refused reject ready budget s obs
  have path := accept.run ready budget
  simp only [finish,ite_true]
  split
  next low =>
    rw [ite_eq_left low] at path
    exact ⟨path,rfl,rfl⟩
  next high =>
    rw [ite_eq_right high] at path
    obtain ⟨u,(_|n),endState,same,remaining,depth,executed⟩ := path
    · omega
    rw [executed]
    have stop := terminal (fuel:=n) false rfl endState (read rfl).1 (by decide)
    obtain ⟨v,bytes,h,out,left,clean⟩ := stop
    exact ⟨rfl,v,bytes,h,out.trans (read rfl).2,left.trans remaining,
      clean.accounts.trans (same.accounts.trans accounts),
      clean.substate.trans (same.substate.trans substate),clean.env.trans (same.env.trans env)⟩

theorem paddedMemory (raw data : Bytes)
    (mem : m ++ List.replicate 28 0 = put (LibraryCall.buffer raw) 0 (data.take 32)) :
    m.length = 68 := by
  have h := congrArg List.length mem
  simp only [List.length_append,List.length_replicate,put] at h
  have small : (data.take 32).length ≤ 32 := by simp
  split at h
  · rw [LibraryCall.buffer_length] at h
    omega
  · simp only [slice,List.take_zero, List.length_append,List.length_nil,List.length_replicate,
      List.length_drop,LibraryCall.buffer_length] at h
    omega

theorem returned (raw data : Bytes)
    (mem : m ++ List.replicate 28 0 = put (LibraryCall.buffer raw) 0 (data.take 32))
    (size : data.length = 32) : 32 ≤ m.length ∧ slice m 0 32 = data := by
  have h := paddedMemory raw data mem
  refine ⟨by omega, ?_⟩
  have output := (echo (LibraryCall.buffer raw) data size).2
  rw [←mem,sliceTaken (by simp [h]), List.drop_zero,
      List.take_append_of_le_length (by omega : 32 ≤ m.length)] at output
  rw [sliceTaken (by omega),List.drop_zero]
  exact output

end FormalEVM.Bridge.Pure.Client

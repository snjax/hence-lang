import FormalEVM.Proof.Cell.Tight.Code
import FormalEVM.Proof.Cell.Run
import FormalEVM.Proof.Segments

namespace FormalEVM.Proof.Cell.Tight
open EVM
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

private theorem positive (s : Storage.State) : 0 < load s := by
  unfold load Storage.sloadCost
  split <;> decide

theorem beforeWrite (plain : Bool) (r w : Nat) (b : Bytes) (i : Input) :
    Path (runtime plain r w b) i ⟨47,[],[]⟩ 8 ⟨51,[0,x i],[]⟩ := by
  refine Path.first (g := 3) (b := ⟨49,[4],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨50,[x i],[]⟩) rfl (by simp) ?_
  exact Path.first (g := 2) (b := ⟨51,[0,x i],[]⟩) rfl (by simp) (.refl _)

theorem loadUpdate (plain : Bool) (r w : Nat) (b : Bytes) (i : Input) (e : Storage.Env) (s : Storage.State) :
    Storage.Plain (runtime plain r w b) i e ⟨51,[0,x i],[]⟩ s (load s)
      ⟨52,[s.current 0,x i],[]⟩ (s.touch 0) :=
  Storage.one rfl ⟨positive s,by simp⟩

theorem loadView (plain : Bool) (r w : Nat) (b : Bytes) (i : Input) (e : Storage.Env) (s : Storage.State) :
    Storage.Plain (runtime plain r w b) i e ⟨19,[0],[]⟩ s (load s)
      ⟨20,[s.current 0],[]⟩ (s.touch 0) :=
  Storage.one rfl ⟨positive s,by simp⟩

theorem send (plain : Bool) (r w : Nat) (b : Bytes) (i : Input) (n : Nat) :
    Path (runtime plain r w b) i ⟨20,[n],[]⟩ 13 ⟨25,[0,32],write 32 n⟩ ∧
    step (runtime plain r w b) i ⟨25,[0,32],write 32 n⟩ = .halt 0 false (write 32 n) := by
  refine ⟨?_,?_⟩
  · refine Path.first (g := 2) (b := ⟨21,[0,n],[]⟩) rfl (by simp) ?_
    refine Path.first (g := 6) (b := ⟨22,[],write 32 n⟩) ?_ (by simp) ?_
    · rw [step]
      dsimp only
      rw [show (runtime plain r w b)[21]? = some 0x52 by rfl]
      change Action.next 6 ⟨22,[],put [] 0 (write 32 n)⟩ = _
      have nonempty : write 32 n ≠ [] := by intro h; have len := congrArg List.length h; simp at len
      simp [put,slice,nonempty]
    refine Path.first (g := 3) (b := ⟨24,[32],write 32 n⟩) rfl (by simp) ?_
    exact Path.first (g := 2) (b := ⟨25,[0,32],write 32 n⟩) rfl (by simp) (.refl _)
  · change Action.halt (expand (write 32 n) 0 32) false (slice (write 32 n) 0 32) = _
    have eq : slice (write 32 n) 0 32 = write 32 n := by
      simp [slice, List.take_of_length_le]
    rw [eq,expand,write_length]
    rfl

theorem rejected (plain : Bool) (r w : Nat) (b : Bytes) (i : Input) (stack : List Nat)
    (small : stack.length ≤ 2) :
    Path (runtime plain r w b) i ⟨26,stack,[]⟩ 5 ⟨29,0::0::stack,[]⟩ ∧
    step (runtime plain r w b) i ⟨29,0::0::stack,[]⟩ = .halt 0 true [] := by
  refine ⟨?_,rfl⟩
  refine Path.first (g := 1) (b := ⟨27,stack,[]⟩) rfl (by simp; omega) ?_
  refine Path.first (g := 2) (b := ⟨28,0::stack,[]⟩) rfl (by simp; omega) ?_
  exact Path.first (g := 2) (b := ⟨29,0::0::stack,[]⟩) rfl (by simp; omega) (.refl _)


variable {r w cost : Nat} {plain : Bool} {b : Bytes} {i : Input}
  {s t : Storage.State} {e : Storage.Env}

theorem abort {stack : List Nat}
    (p : Storage.Plain (runtime plain r w b) i e {} s cost ⟨26,stack,[]⟩ t)
    (small : stack.length ≤ 2) (gas : Nat) :
    Storage.run (runtime plain r w b) i e gas s = refused s (cost+5) gas := by
  obtain ⟨path,h⟩ := rejected plain r w b i stack small
  exact Storage.stop (Storage.join p (Storage.Path.ofPure path)) (Storage.step_halt h) gas

theorem readResult (p : Path (runtime plain r w b) i {} 48 ⟨19,[0],[]⟩)
    (s : Storage.State) (e : Storage.Env) (gas : Nat) :
    Storage.run (runtime plain r w b) i e gas s = viewed 61 s gas := by
  obtain ⟨post,h⟩ := send plain r w b i (s.current 0)
  have body := Storage.join (Storage.Path.ofPure p) (loadView plain r w b i e s)
  have last := Storage.stop (Storage.join body (Storage.Path.ofPure post)) (Storage.step_halt h) gas
  rw [show 48 + load s + 13 = 61 + load s by omega] at last
  exact last

end FormalEVM.Proof.Cell.Tight

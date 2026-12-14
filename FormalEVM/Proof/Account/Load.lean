import FormalEVM.Proof.Account.Code
import FormalEVM.Proof.Library
import FormalEVM.Proof.Account.Receipt
import FormalEVM.Proof.Segments

namespace FormalEVM.Proof.Account
open EVM
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

private theorem positive (s : Storage.State) (k : Nat) : 0 < load s k := by
  unfold load Storage.sloadCost
  split <;> decide

theorem loadUpdate (r w : Nat) (b : Bytes) (i : Input) (e : Storage.Env) (s : Storage.State) :
    Storage.Plain (front r w ++ b) i e ⟨57,[x i],[]⟩ s (2 + load s e.caller)
      ⟨59,[s.current e.caller,x i],[]⟩ (s.touch e.caller) := by
  refine Storage.first (g := 2) (b := ⟨58,[e.caller,x i],[]⟩) (t := s) rfl (by simp) ?_
  rw [Nat.add_sub_cancel_left]
  exact Storage.one rfl ⟨positive s _,by simp⟩

variable {fused : Bool}

theorem loadView (r w : Nat) (b : Bytes) (i : Input) (e : Storage.Env) (s : Storage.State) :
    Storage.Plain (image r w b fused) i e ⟨43,[x i],[]⟩ s (load s (x i))
      ⟨44,[s.current (x i)],[]⟩ (s.touch (x i)) :=
  Storage.one rfl ⟨positive s _,by simp⟩

theorem send (r w : Nat) (b : Bytes) (i : Input) (n : Nat) :
    Path (image r w b fused) i ⟨44,[n],[]⟩ 12 ⟨48,[0,32],write 32 n⟩ ∧
    step (image r w b fused) i ⟨48,[0,32],write 32 n⟩ = .halt 0 false (write 32 n) := by
  refine ⟨?_,?_⟩
  · refine Path.first (g := 2) (b := ⟨45,[0,n],[]⟩) rfl (by simp) ?_
    refine Path.first (g := 6) (b := ⟨46,[],write 32 n⟩) ?_ (by simp) ?_
    · rw [step]
      dsimp only
      rw [show (image r w b fused)[45]? = some 0x52 by rfl]
      change Action.next 6 ⟨46,[],put [] 0 (write 32 n)⟩ = _
      have nonempty : write 32 n ≠ [] := by intro h; have len := congrArg List.length h; simp at len
      simp [put,slice,nonempty]
    refine Path.first (g := 2) (b := ⟨47,[32],write 32 n⟩) ?_ (by simp) ?_
    · change Action.next 2 ⟨47,[32 * words (write 32 n).length],write 32 n⟩ = _
      rw [write_length]; rfl
    exact Path.first (g := 2) (b := ⟨48,[0,32],write 32 n⟩) rfl (by simp) (.refl _)
  · change Action.halt (expand (write 32 n) 0 32) false (slice (write 32 n) 0 32) = _
    have eq : slice (write 32 n) 0 32 = write 32 n := by
      simp [slice, List.take_of_length_le]
    rw [eq,expand,write_length]
    rfl

theorem rejected (r w : Nat) (b : Bytes) (i : Input) (stack : List Nat)
    (small : stack.length ≤ 3) :
    Path (image r w b fused) i ⟨49,stack,[]⟩ 5 ⟨52,0::0::stack,[]⟩ ∧
    step (image r w b fused) i ⟨52,0::0::stack,[]⟩ = .halt 0 true [] := by
  refine ⟨?_,rfl⟩
  refine Path.first (g := 1) (b := ⟨50,stack,[]⟩) rfl (by simp; omega) ?_
  refine Path.first (g := 2) (b := ⟨51,0::stack,[]⟩) rfl (by simp; omega) ?_
  exact Path.first (g := 2) (b := ⟨52,0::0::stack,[]⟩) rfl (by simp; omega) (.refl _)


variable {r w cost : Nat} {b : Bytes} {i : Input}
  {s t : Storage.State} {e : Storage.Env}

theorem abort {stack : List Nat}
    (p : Storage.Plain (image r w b fused) i e {} s cost ⟨49,stack,[]⟩ t)
    (small : stack.length ≤ 3) (gas : Nat) :
    Storage.run (image r w b fused) i e gas s = refused s (cost+5) gas := by
  obtain ⟨path,h⟩ := rejected (fused := fused) r w b i stack small
  exact Storage.stop (Storage.join p (Storage.Path.ofPure path)) (Storage.step_halt h) gas

theorem readResult (p : Path (image r w b fused) i {} 94 ⟨43,[x i],[]⟩)
    (s : Storage.State) (e : Storage.Env) (gas : Nat) :
    Storage.run (image r w b fused) i e gas s = viewed 106 (x i) s gas := by
  obtain ⟨post,h⟩ := send (fused := fused) r w b i (s.current (x i))
  have body := Storage.join (Storage.Path.ofPure p) (loadView r w b i e s)
  have last := Storage.stop (Storage.join body (Storage.Path.ofPure post)) (Storage.step_halt h) gas
  rw [show 94 + load s (x i) + 12 = 106 + load s (x i) by omega] at last
  exact last

end FormalEVM.Proof.Account

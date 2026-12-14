import FormalEVM.Proof.Cell.Dispatch
import FormalEVM.Proof.Segments

namespace FormalEVM.Proof.Cell
open EVM
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

def load (s : Storage.State) := Storage.sloadCost (s.warm 0)

private theorem positive (s : Storage.State) : 0 < load s := by
  unfold load Storage.sloadCost
  split <;> decide

theorem beforeView (r w : Nat) (b : Bytes) (i : Input) :
    Path (runtime r w b) i ⟨31,[],[]⟩ 2 ⟨32,[0],[]⟩ := by
  exact Path.first (g := 2) (b := ⟨32,[0],[]⟩) rfl (by simp) (.refl _)

theorem beforeWrite (r w : Nat) (b : Bytes) (i : Input) :
    Path (runtime r w b) i ⟨53,[sig i],[]⟩ 8 ⟨57,[0,x i,sig i],[]⟩ := by
  refine Path.first (g := 3) (b := ⟨55,[4,sig i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨56,[x i,sig i],[]⟩) rfl (by simp) ?_
  exact Path.first (g := 2) (b := ⟨57,[0,x i,sig i],[]⟩) rfl (by simp) (.refl _)

theorem loadUpdate (r w : Nat) (b : Bytes) (i : Input) (e : Storage.Env) (s : Storage.State) :
    Storage.Plain (runtime r w b) i e ⟨57,[0,x i,sig i],[]⟩ s (load s)
      ⟨58,[s.current 0,x i,sig i],[]⟩ (s.touch 0) :=
  Storage.one rfl ⟨positive s,by simp⟩

theorem loadView (r w : Nat) (b : Bytes) (i : Input) (e : Storage.Env) (s : Storage.State) :
    Storage.Plain (runtime r w b) i e ⟨32,[0],[]⟩ s (load s)
      ⟨33,[s.current 0],[]⟩ (s.touch 0) :=
  Storage.one rfl ⟨positive s,by simp⟩

theorem send (r w : Nat) (b : Bytes) (i : Input) (n : Nat) :
    Path (runtime r w b) i ⟨33,[n],[]⟩ 13 ⟨38,[0,32],write 32 n⟩ ∧
    step (runtime r w b) i ⟨38,[0,32],write 32 n⟩ = .halt 0 false (write 32 n) := by
  refine ⟨?_,?_⟩
  · refine Path.first (g := 2) (b := ⟨34,[0,n],[]⟩) rfl (by simp) ?_
    refine Path.first (g := 6) (b := ⟨35,[],write 32 n⟩) ?_ (by simp) ?_
    · rw [step]
      dsimp only
      rw [show (runtime r w b)[34]? = some 0x52 by rfl]
      change Action.next 6 ⟨35,[],put [] 0 (write 32 n)⟩ = _
      have nonempty : write 32 n ≠ [] := by intro h; have len := congrArg List.length h; simp at len
      simp [put,slice,nonempty]
    refine Path.first (g := 3) (b := ⟨37,[32],write 32 n⟩) rfl (by simp) ?_
    exact Path.first (g := 2) (b := ⟨38,[0,32],write 32 n⟩) rfl (by simp) (.refl _)
  · change Action.halt (expand (write 32 n) 0 32) false (slice (write 32 n) 0 32) = _
    have eq : slice (write 32 n) 0 32 = write 32 n := by
      simp [slice, List.take_of_length_le]
    rw [eq,expand,write_length]
    rfl

def refused (s : Storage.State) (cost gas : Nat) : Storage.Outcome :=
  if gas < cost then (.exception,s) else (.done true [] (gas-cost),s)

def viewed (price : Nat) (s : Storage.State) (gas : Nat) : Storage.Outcome :=
  if gas < price + load s then (.exception,s)
  else (.done false (write 32 (s.current 0)) (gas-(price+load s)),s.touch 0)

variable {r w cost : Nat} {b : Bytes} {i : Input} {s t : Storage.State} {e : Storage.Env}

theorem abort {stack : List Nat}
    (p : Storage.Plain (runtime r w b) i e {} s cost ⟨39,stack,[]⟩ t)
    (small : stack.length ≤ 2) (gas : Nat) :
    Storage.run (runtime r w b) i e gas s = refused s (cost+5) gas := by
  obtain ⟨path,h⟩ := rejected r w b i stack small
  exact Storage.stop (Storage.join p (Storage.Path.ofPure path)) (Storage.step_halt h) gas

theorem readResult (p : Path (runtime r w b) i {} 68 ⟨31,[],[]⟩)
    (s : Storage.State) (e : Storage.Env) (gas : Nat) :
    Storage.run (runtime r w b) i e gas s = viewed 83 s gas := by
  obtain ⟨post,h⟩ := send r w b i (s.current 0)
  have body := Storage.join (Storage.Path.ofPure (p.trans (beforeView r w b i))) (loadView r w b i e s)
  have last := Storage.stop (Storage.join body (Storage.Path.ofPure post)) (Storage.step_halt h) gas
  rw [show 68 + 2 + load s + 13 = 83 + load s by omega] at last
  exact last

end FormalEVM.Proof.Cell

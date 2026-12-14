import FormalEVM.IR.Dispatch

namespace FormalEVM.IR.Region
open EVM
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

variable {c : Bytes} {pc len dest x : Nat} {i : Input}

def gate (c : Bytes) (pc len dest : Nat) :=
  sees c pc [.op 0x5b,.lit 1 len,.op 0x36,.op 0x10,.op 0x34,.op 0x17,.lit 2 dest,.op 0x57]

def allowed (len : Nat) (i : Input) := i.value = 0 ∧ len ≤ i.data.length

instance (len : Nat) (i : Input) : Decidable (allowed len i) := by unfold allowed; infer_instance

theorem guard (h : gate c pc len dest = true) (bad : reject c dest = true) :
    Path c i ⟨pc,[x],[]⟩ 27 ⟨if allowed len i then pc+11 else dest,[x],[]⟩ := by
  simp only [gate,sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨a,⟨b,v⟩,d,f,j,k,⟨l,u⟩,z,_⟩ := h
  have valid := of_decide_eq_true (Bool.and_eq_true_iff.mp bad).2
  refine Path.first (g := 1) (b := ⟨pc+1,[x],[]⟩) ?_ (by simp) ?_
  · simp only [step,a]
  refine Path.first (Proof.Steps.push1 b v) (by simp) ?_
  refine Path.first (g := 2) (b := ⟨pc+4,[i.data.length,len,x],[]⟩) ?_ (by simp) ?_
  · simp only [step,d]
  refine Path.first (g := 3) (b := ⟨pc+5,[flag (i.data.length < len),x],[]⟩) ?_ (by simp) ?_
  · simp only [step,f]
  refine Path.first (g := 2) (b := ⟨pc+6,[i.value,flag (i.data.length < len),x],[]⟩) ?_ (by simp) ?_
  · simp only [step,j]
  refine Path.first (g := 3) (b := ⟨pc+7,[i.value ||| flag (i.data.length < len),x],[]⟩) ?_ (by simp) ?_
  · simp only [step,k]
  refine Path.first (push2 l u) (by simp) ?_
  refine Path.first (Proof.Steps.conditional z valid) (by simp) ?_
  have ok : i.value ||| flag (i.data.length < len) = 0 ↔ allowed len i := by
    simp [allowed,Nat.or_eq_zero_iff,flag]
  simp only [ok]
  exact .refl _

def viewCode (c : Bytes) (pc slot : Nat) :=
  sees c pc [.lit 1 slot,.op 0x54,.op 0x5f,.op 0x52,.lit 1 32,.op 0x5f,.op 0xf3]

def viewed (s : Storage.State) (slot paid gas : Nat) : Storage.Outcome :=
  let cost := paid + 3 + Storage.sloadCost (s.warm slot) + 13
  if gas < cost then (.exception,s)
  else (.done false (write 32 (s.current slot)) (gas-cost),s.touch slot)

theorem view {slot paid : Nat} {e : Storage.Env} {s : Storage.State}
    (ok : viewCode c pc slot = true)
    (path : Storage.Plain c i e {} s paid ⟨pc,[x],[]⟩ s) (gas : Nat) :
    Storage.run c i e gas s = viewed s slot paid gas := by
  simp only [viewCode,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨a,k⟩,b,d,f,⟨j,v⟩,l,r,_⟩ := ok
  have first : Path c i ⟨pc,[x],[]⟩ 3 ⟨pc+2,[slot,x],[]⟩ :=
    Path.first (Proof.Steps.push1 a k) (by simp) (.refl _)
  have before := Storage.join (Storage.join path (Storage.Path.ofPure first)) (load b (by simp))
  let n := s.current slot
  have tail : Path c i ⟨pc+3,[n,x],[]⟩ 13 ⟨pc+8,[0,32,x],write 32 n⟩ := by
    refine Path.first (g := 2) (b := ⟨pc+4,[0,n,x],[]⟩) ?_ (by simp) ?_
    · simp only [step,d]
    refine Path.first (g := 6) (b := ⟨pc+5,[x],write 32 n⟩) ?_ (by simp) ?_
    · simp only [step,f]
      change Action.next 6 ⟨pc+5,[x],put [] 0 (write 32 n)⟩ = _
      have nonempty : write 32 n ≠ [] := by intro h; have len := congrArg List.length h; simp at len
      simp [put,slice,nonempty]
    refine Path.first (Proof.Steps.push1 j v) (by simp) ?_
    refine Path.first (g := 2) (b := ⟨pc+8,[0,32,x],write 32 n⟩) ?_ (by simp) (.refl _)
    simp only [step,l]
  have stop : step c i ⟨pc+8,[0,32,x],write 32 n⟩ = .halt 0 false (write 32 n) := by
    simp only [step,r]
    simp [expand,slice,List.take_of_length_le]
    <;> rfl
  exact Storage.stop (Storage.join before (Storage.Path.ofPure tail)) (Storage.step_halt stop) gas

end FormalEVM.IR.Region

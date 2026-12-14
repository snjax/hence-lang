import FormalEVM.IR.Encoding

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

namespace Encoding

def viewCode (f : Encoding) (c : Bytes) (pc key : Nat) :=
  sees c pc [.lit (f.slot key) key,.op 0x54] &&
  sees c (pc+1+f.slot key+1) [.op 0x5f,.op 0x52,.lit 1 32,.op 0x5f,.op 0xf3]

def viewed (f : Encoding) (s : Storage.State) (key paid gas : Nat) : Storage.Outcome :=
  let cost := paid + f.fee key + Storage.sloadCost (s.warm key) + 13
  if gas < cost then (.exception,s)
  else (.done false (write 32 (s.current key)) (gas-cost),s.touch key)

theorem view {f : Encoding} {key paid : Nat} {e : Storage.Env} {s : Storage.State}
    (ok : f.viewCode c pc key = true)
    (path : Storage.Plain c i e {} s paid ⟨pc,[x],[]⟩ s) (gas : Nat) :
    Storage.run c i e gas s = f.viewed s key paid gas := by
  obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at first
  obtain ⟨⟨a,k⟩,b,_⟩ := first
  have start := f.pushSlot (k := key) (i := i) (xs := [x]) a k (by simp)
  have before := Storage.join (Storage.join path (Storage.Path.ofPure start)) (load b (by simp))
  obtain ⟨tail,stop⟩ := sendWord (i := i) (x := x) (v := s.current key) last
  exact Storage.stop (Storage.join before (Storage.Path.ofPure tail)) (Storage.step_halt stop) gas

end Encoding

abbrev viewCode := Encoding.standard.viewCode
abbrev viewed := Encoding.standard.viewed

theorem view {slot paid : Nat} {e : Storage.Env} {s : Storage.State}
    (ok : viewCode c pc slot = true)
    (path : Storage.Plain c i e {} s paid ⟨pc,[x],[]⟩ s) (gas : Nat) :
    Storage.run c i e gas s = viewed s slot paid gas :=
  Encoding.view ok path gas

end FormalEVM.IR.Region

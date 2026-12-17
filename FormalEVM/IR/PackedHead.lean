import FormalEVM.IR.GatedHead
import FormalEVM.IR.IndexedGuard

/-! A short table of positive offsets relative to PC, packed in PUSHn.
Each slot must be empty (pointing at rejection) or unique. The full selector is
checked together with the ABI guard after the indirect jump. -/
namespace FormalEVM.IR.Packed
open EVM Region Bucket
set_option maxHeartbeats 1800000
variable {c : Bytes} {pc d : Nat} {i : Input}

def active (p : Plan) := match p.encoding with
  | .packed _ => true
  | _ => false

def divisor (p : Plan) := match p.mode with
  | .divisor k => k
  | _ => 0

def argSize (p : Plan) (slot : Nat) := match p.encoding with
  | .packed sizes => sizes[slot]?.getD 0
  | _ => 0

def reject (p : Plan) := 17 + divisor p

def head (c : Bytes) (d : Nat) :=
  decide (0 < d ∧ d ≤ 32) && GatedBucket.header c 0 &&
  decide ((c[5]?.getD 0).toNat = 95 + d) &&
  sees c (6+d) [.lit 1 d,.op 0x82,.op 0x06,.lit 1 (32-d),.op 0x01,.op 0x1a,.op 0x58,.op 0x01,.op 0x56]

def table (c : Bytes) (d : Nat) := read d (c.drop 6)

def target (c : Bytes) (d k : Nat) :=
  ((6+d+8) + byteAt (((32-d)+k) % modulus) (table c d)) % modulus

private theorem push (h : (c[pc]?.getD 0).toNat = 95 + d) (pos : 0 < d) (bound : d ≤ 32) (s : Nat) :
    step c i ⟨pc,[s],[]⟩ = .next 3 ⟨pc+1+d,[read d (c.drop (pc+1)),s],[]⟩ := by
  have wd : width (95+d) = d := by unfold width; split <;> omega
  unfold step; dsimp only; rw [h]
  split
  all_goals first | omega | simp only [wd,pos,↓reduceIte]

theorem arrive (h : head c d = true) (good : target c d (sig i % d) ∈ jumpdests c) :
    Path c i ⟨0,[],[]⟩ 47 ⟨target c d (sig i % d),[sig i],[]⟩ := by
  simp only [head,sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨pos,bound⟩,pre⟩,a⟩,⟨b,bv⟩,dup,op,⟨add,av⟩,plus,get,here,relative,j,_⟩ := h
  let t := table c d
  let s := sig i
  let k := s % d
  let offset := byteAt (((32-d)+k) % modulus) t
  refine Path.trans (extra := 36) (GatedBucket.extract pre) ?_
  refine Path.first (push a pos bound s) (by simp) ?_
  refine Path.first (Proof.Steps.push1 b bv) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨6+d+3,[s,d,t,s],[]⟩) ?_ (by simp) ?_
  · unfold step; dsimp only; rw [dup]; rfl
  refine Path.first (g := 5) (b := ⟨6+d+4,[k,t,s],[]⟩) ?_ (by simp) ?_
  · simp only [step,op,ite_eq_right (Nat.ne_of_gt pos)]; rfl
  refine Path.first (Proof.Steps.push1 add av) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨6+d+7,[((32-d)+k) % modulus,t,s],[]⟩) ?_ (by simp) ?_
  · unfold step; dsimp only; rw [plus]; rfl
  refine Path.first (g := 3) (b := ⟨6+d+8,[offset,s],[]⟩) ?_ (by simp) ?_
  · unfold step; dsimp only; rw [get]; rfl
  refine Path.first (g := 2) (b := ⟨6+d+9,[6+d+8,offset,s],[]⟩) ?_ (by simp) ?_
  · unfold step; dsimp only; rw [here]; rfl
  refine Path.first (g := 3) (b := ⟨6+d+10,[target c d k,s],[]⟩) ?_ (by simp) ?_
  · unfold step; dsimp only; rw [relative]; rfl
  refine Path.first (g := 8) (b := ⟨target c d (sig i % d),[sig i],[]⟩) ?_ (by simp) (.refl _)
  simp only [step,j,ite_eq_left good,k,s]

end FormalEVM.IR.Packed

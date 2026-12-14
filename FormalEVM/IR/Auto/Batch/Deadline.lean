import FormalEVM.IR.Auto.Batch.Source

/-! A creation-time checked addition. The caller establishes TIMESTAMP.
The checked site starts with its result on the stack and ends at SSTORE.
All instruction and immediate bytes must belong to the fixed initcode. -/
namespace FormalEVM.IR.Auto.Batch.Deadline
open EVM Region Proof.Inventory.Boot

def carryTest : List Insn :=
  [.op 0x01, .op 0x80, .op 0x91, .op 0x11, .lit 1 denial, .op 0x57]

def keyPC (pc delay : Nat) := advance (pc+1) delay + 7

def after (pc delay key : Nat) := advance (keyPC pc delay) key + 1

def checked (c : Bytes) (pc delay key : Nat) : Bool :=
  site c pc [.op 0x80] &&
  checkedLiteral c (pc+1) delay &&
  site c (advance (pc+1) delay) carryTest &&
  checkedLiteral c (keyPC pc delay) key &&
  site c (advance (keyPC pc delay) key) [.op 0x55]

def fee (delay : Nat) := 3 + pushFee delay + 25

def paid (s : Storage.State) (now delay key : Nat) :=
  fee delay + pushFee key + price s {} key (now+delay)

variable {c m : Bytes} {pc delay key : Nat} {i : Input} {s : Storage.State}

private theorem testAt (ok : sees c pc carryTest = true) (dest : denial ∈ jumpdests c)
    (x y : Nat) :
    Path c i ⟨pc,[y,x,x],m⟩ 25
      ⟨if x > (x+y)%modulus then denial else pc+7,[(x+y)%modulus],m⟩ := by
  simp only [carryTest,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨a,d,w,g,⟨p,t⟩,j,_⟩ := ok
  let z := (x+y)%modulus
  refine Path.first (g := 3) (b := ⟨pc+1,[z,x],m⟩) ?_ (by simp) ?_
  · simp only [step,a,z,Nat.add_comm y x]
  refine Path.first (g := 3) (b := ⟨pc+2,[z,z,x],m⟩) ?_ (by simp) ?_
  · simp only [step,d]; rfl
  refine Path.first (g := 3) (b := ⟨pc+3,[x,z,z],m⟩) ?_ (by simp) ?_
  · simp only [step,w]; rfl
  refine Path.first (g := 3) (b := ⟨pc+4,[flag (x > z),z],m⟩) ?_ (by simp) ?_
  · simp only [step,g]
  refine Path.first (g := 3) (b := ⟨pc+6,[denial,flag (x > z),z],m⟩)
    (Proof.Steps.push1 p t) (by simp) ?_
  refine Path.first (g := 10) ?_ (by simp) (.refl _)
  rw [Proof.Steps.conditional j dest]
  simp only [Proof.flag_zero,ite_not,z]

private theorem branch (data : Bytes) (ok : checked c pc delay key = true)
    (dest : denial ∈ jumpdests (c ++ data)) (now : Fin modulus) :
    Path (c ++ data) i ⟨pc,[now.val],m⟩ (fee delay)
      ⟨if now.val+delay < modulus then keyPC pc delay else denial,
        [(now.val+delay)%modulus],m⟩ := by
  simp only [checked,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨op,value⟩,test⟩,_⟩,_⟩ := ok
  have dup := site.append op data
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at dup
  have start : Path (c ++ data) i ⟨pc,[now.val],m⟩ 3 ⟨pc+1,[now.val,now.val],m⟩ := by
    refine Path.first (g := 3) ?_ (by simp) (.refl _)
    simp only [step,dup.1]; rfl
  have literalOK := checkedLiteral.append value data
  have push := pushMemory (i := i) (m := m) (xs := [now.val,now.val]) literalOK (by simp)
  have path := (start.trans push).trans (testAt (site.append test data) dest now.val delay)
  have bound : delay < modulus := by
    simp only [literal,sees,Bool.and_eq_true,decide_eq_true_eq] at literalOK
    rw [← literalOK.2.1.2]
    exact Nat.lt_of_lt_of_le (read_lt _ _) (Nat.pow_le_pow_right (by decide : 0 < 256) literalOK.1)
  have carry : now.val > (now.val+delay)%modulus ↔ ¬ now.val+delay < modulus := by
    by_cases fits : now.val+delay < modulus
    · rw [Nat.mod_eq_of_lt fits]; omega
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  simp only [carry,ite_not] at path
  exact path

theorem overflow (data : Bytes) (ok : checked c pc delay key = true)
    (dest : denial ∈ jumpdests (c ++ data)) (now : Fin modulus)
    (bad : modulus ≤ now.val+delay) :
    Path (c ++ data) i ⟨pc,[now.val],m⟩ (fee delay)
      ⟨denial,[(now.val+delay)%modulus],m⟩ := by
  simpa only [ite_eq_right (Nat.not_lt_of_ge bad)] using branch (m := m) (i := i) data ok dest now

theorem save (sender addr : Nat) (data : Bytes) (ok : checked c pc delay key = true)
    (dest : denial ∈ jumpdests (c ++ data)) (now : Fin modulus)
    (fits : now.val+delay < modulus) :
    ∃ need, Storage.Path (c ++ data) i {caller := sender,self := addr}
      ⟨pc,[now.val],m⟩ s (paid s now.val delay key) need
      ⟨after pc delay key,[],m⟩ (s.store {} key (now.val+delay)) ∧
      need ≤ paid s now.val delay key + 2301 := by
  have path := branch (m := m) (i := i) data ok dest now
  rw [ite_eq_left fits,Nat.mod_eq_of_lt fits] at path
  simp only [checked,Bool.and_eq_true] at ok
  obtain ⟨⟨_,keyOK⟩,op⟩ := ok
  have push := pushMemory (i := i) (m := m) (xs := [now.val+delay])
    (checkedLiteral.append keyOK data) (by simp)
  have st := site.append op data
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at st
  have put := store (s := s) (i := i) (e := {caller := sender,self := addr})
    (xs := []) (mem := m) (k := key) (v := now.val+delay) st.1 rfl (by decide)
  change Storage.Path _ _ _ _ _ (price s {} key (now.val+delay))
    (max 2301 (price s {} key (now.val+delay))) _ (s.store {} key (now.val+delay)) at put
  refine ⟨_, (Storage.Path.ofPure (path.trans push)).trans put, ?_⟩
  unfold paid
  omega

end FormalEVM.IR.Auto.Batch.Deadline

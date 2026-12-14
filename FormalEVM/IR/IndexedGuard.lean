import FormalEVM.IR.Indexed

namespace FormalEVM.IR.Indexed
open EVM Region
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

def guard (c : Bytes) (pc tag len dst : Nat) :=
  sees c pc [.op 0x5b,.lit 4 tag,.op 0x18,.op 0x34,.op 0x17] &&
  (if len = 4 then sees c (pc+9) [.lit 1 dst,.op 0x57]
   else sees c (pc+9) [.lit 1 len,.op 0x36,.op 0x10,.op 0x17,.lit 1 dst,.op 0x57]) &&
  decide (dst ∈ jumpdests c)

def invalid (i : Input) (tag len : Nat) :=
  let wrong := i.value ||| (tag ^^^ sig i)
  if len = 4 then wrong else flag (i.data.length < len) ||| wrong

def price (len : Nat) := if len = 4 then 25 else 36
def body (pc len : Nat) := if len = 4 then pc+12 else pc+17

variable {c : Bytes} {i : Input} {pc tag len dst : Nat}

private theorem beginGuard (h : sees c pc [.op 0x5b,.lit 4 tag,.op 0x18,.op 0x34,.op 0x17] = true) :
    Path c i ⟨pc,[sig i],[]⟩ 12 ⟨pc+9,[i.value ||| (tag ^^^ sig i)],[]⟩ := by
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨a,⟨b,v⟩,d,e,f,_⟩ := h
  refine Path.first (g := 1) (b := ⟨pc+1,[sig i],[]⟩) ?_ (by simp) ?_
  · simp only [step,a]
  refine Path.first (Proof.Steps.push4 b v) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨pc+7,[tag ^^^ sig i],[]⟩) ?_ (by simp) ?_
  · simp only [step,d]
  refine Path.first (g := 2) (b := ⟨pc+8,[i.value,tag ^^^ sig i],[]⟩) ?_ (by simp) ?_
  · simp only [step,e]
  refine Path.first (g := 3) (b := ⟨pc+9,[i.value ||| (tag ^^^ sig i)],[]⟩) ?_ (by simp) (.refl _)
  simp only [step,f]

theorem checkGuard (h : guard c pc tag len dst = true) :
    Path c i ⟨pc,[sig i],[]⟩ (price len)
      ⟨if invalid i tag len = 0 then body pc len else dst,[],[]⟩ := by
  simp only [guard,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨pre,h⟩,dest⟩ := h
  by_cases sz : len = 4
  · simp only [sz,invalid,price,body,↓reduceIte] at h ⊢
    simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨a,v⟩,b,_⟩ := h
    refine Path.trans (extra := 13) (beginGuard pre) ?_
    refine Path.first (Proof.Steps.push1 a v) (by simp) ?_
    exact .cons (Proof.Steps.conditional b dest) (by simp) (.refl _)
  · simp only [sz,invalid,price,body,↓reduceIte] at h ⊢
    simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨a,v⟩,b,d,e,⟨f,u⟩,g,_⟩ := h
    refine Path.trans (extra := 24) (beginGuard pre) ?_
    refine Path.first (Proof.Steps.push1 a v) (by simp) ?_
    let x := i.value ||| (tag ^^^ sig i)
    refine Path.first (g := 2) (b := ⟨pc+12,[i.data.length,len,x],[]⟩) ?_ (by simp) ?_
    · simp only [step,b]; rfl
    refine Path.first (g := 3) (b := ⟨pc+13,[flag (i.data.length < len),x],[]⟩) ?_ (by simp) ?_
    · simp only [step,d]
    refine Path.first (g := 3) (b := ⟨pc+14,[flag (i.data.length < len) ||| x],[]⟩) ?_ (by simp) ?_
    · simp only [step,e]
    refine Path.first (Proof.Steps.push1 f u) (by simp) ?_
    exact .cons (Proof.Steps.conditional g dest) (by simp) (.refl _)

end FormalEVM.IR.Indexed

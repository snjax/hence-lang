import FormalEVM.IR.Auto.Parameter.Entry

namespace FormalEVM.IR.Auto.Parameter
open EVM Region
open Proof.Inventory.Boot (copyFee)

variable {c rt data : Bytes} {i : Input} {src bits : Nat}

def loadFee (n : Nat) := 3 + (3 + (2 + (copyFee (n+32) + 9)))

/-- One copy populates memory with the runtime followed by the argument.
    MLOAD reads the word even if runtime length is not aligned. -/
theorem load (ok : sees c 10 (loader rt.length src) = true)
    (suffix : c.drop src = rt ++ data) (length : data.length = 32) :
    Path c i ⟨10,[],[]⟩ (loadFee rt.length)
      ⟨22,[EVM.read 32 data,rt.length],rt ++ data⟩ := by
  simp only [loader,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨n,w⟩,⟨a,o⟩,z,op,⟨b,d⟩,dup,rd,_⟩ := ok
  have copied : put [] 0 (slice c src (rt.length + 32)) = rt ++ data := by
    rw [show rt.length + 32 = (rt ++ data).length by simp [length]]
    generalize rt ++ data = mem at suffix ⊢
    simp [put,slice,suffix]
  have back : put (rt ++ data) rt.length (slice (rt ++ data) rt.length 32) = rt ++ data := by
    simp [put,slice,length]
  have free : expand (rt ++ data) rt.length 32 = 0 := by simp [expand,length]
  refine Path.cons (g := 3) (b := ⟨13,[rt.length+32],[]⟩) (push2 n w) (by simp) ?_
  refine Path.cons (g := 3) (b := ⟨15,[src,rt.length+32],[]⟩) (Proof.Steps.push1 a o) (by simp) ?_
  refine Path.cons (g := 2) (b := ⟨16,[0,src,rt.length+32],[]⟩) ?_ (by simp) ?_
  · simp only [step,z]
  refine Path.cons (g := copyFee (rt.length+32)) (b := ⟨17,[],rt ++ data⟩) ?_
    ⟨by unfold copyFee; omega,by simp⟩ ?_
  · simp only [step,op,copied]
    rfl
  refine Path.first (g := 3) (b := ⟨20,[rt.length],rt ++ data⟩) (push2 b d) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨21,[rt.length,rt.length],rt ++ data⟩) ?_ (by simp) ?_
  · simp only [step,dup]
    rfl
  refine Path.first (g := 3) ?_ (by simp) (.refl _)
  simp only [step,rd,back,free,List.drop_left,Nat.add_zero]

def guardFee (bits : Nat) := if bits = 256 then 0 else 22

theorem screen (ok : sees c 22 (guard bits) = true) (target : denial bits ∈ jumpdests c) :
    Path c i ⟨22,[EVM.read 32 data,rt.length],rt ++ data⟩ (guardFee bits)
      ⟨if EVM.read 32 data < 2^bits then 22+guardBytes bits else denial bits,
       [EVM.read 32 data,rt.length],rt ++ data⟩ := by
  by_cases full : bits = 256
  · have lim : EVM.read 32 data < 2^256 := EVM.read_lt 32 data
    simp only [full,lim,guardBytes,guardFee,↓reduceIte]
    exact .refl _
  simp only [guard,guardFee,guardBytes,full,↓reduceIte,sees,Bool.and_eq_true,decide_eq_true_eq] at ok ⊢
  obtain ⟨dup,⟨a,w⟩,shr,⟨b,d⟩,j,_⟩ := ok
  let x := EVM.read 32 data
  let m := rt ++ data
  refine Path.first (g := 3) (b := ⟨23,[x,x,rt.length],m⟩) ?_ (by simp) ?_
  · simp only [step,dup]
    rfl
  refine Path.first (g := 3) (b := ⟨25,[bits,x,x,rt.length],m⟩) (Proof.Steps.push1 a w) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨26,[x >>> bits,x,rt.length],m⟩) ?_ (by simp) ?_
  · simp only [step,shr]
  refine Path.first (g := 3) (b := ⟨28,[denial bits,x >>> bits,x,rt.length],m⟩)
    (Proof.Steps.push1 b d) (by simp) ?_
  refine Path.first (g := 10) ?_ (by simp) (.refl _)
  have clean : (x >>> bits = 0) ↔ x < 2^bits := by
    simp [Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff]
  simpa only [clean] using (Proof.Steps.conditional
    (i := i) (s := [x,rt.length]) (mem := m) (x := x >>> bits) j target)

end FormalEVM.IR.Auto.Parameter

import FormalEVM.EVM.Wide
import FormalEVM.Proof.Segments

namespace FormalEVM.EVM.Wide

def At (code : Bytes) (pc : Nat) : List Nat → Prop
  | [] => True
  | b::bs => (code[pc]?.getD 0).toNat = b ∧ At code (pc+1) bs

variable {code : Bytes} {i : Input} {e : Storage.Env} {s : Storage.State}
         {pc : Nat} {m : Bytes} {tail : List Nat}

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def satOps : List Nat := [129, 129, 17, 145, 144, 3, 2]
theorem satPath (ops : At code pc satOps) (a b : Nat) (ha : a < modulus)
    (limit : tail.length ≤ 1000) :
    Storage.Plain code i e ⟨pc,a::b::tail,m⟩ s 23
      ⟨pc+7,(a-b)::tail,m⟩ s := by
  rcases ops with ⟨op0,op1,op2,op3,op4,op5,op6,_⟩
  refine Storage.first (g := 3) (b := ⟨pc+1,b::a::b::tail,m⟩) (t := s)
    (Storage.step_next ?_) (by simp; omega) ?_
  · simp only [EVM.step,op0] <;> rfl
  refine Storage.first (g := 3) (b := ⟨pc+2,a::b::a::b::tail,m⟩) (t := s)
    (Storage.step_next ?_) (by simp; omega) ?_
  · simp only [EVM.step,op1] <;> rfl
  refine Storage.first (g := 3) (b := ⟨pc+3,(flag (a > b))::a::b::tail,m⟩) (t := s)
    (Storage.step_next ?_) (by simp; omega) ?_
  · simp only [EVM.step,op2] <;> rfl
  refine Storage.first (g := 3) (b := ⟨pc+4,b::a::(flag (a > b))::tail,m⟩) (t := s)
    (Storage.step_next ?_) (by simp; omega) ?_
  · simp only [EVM.step,op3] <;> rfl
  refine Storage.first (g := 3) (b := ⟨pc+5,a::b::(flag (a > b))::tail,m⟩) (t := s)
    (Storage.step_next ?_) (by simp; omega) ?_
  · simp only [EVM.step,op4] <;> rfl
  refine Storage.first (g := 3) (b := ⟨pc+6,((a + modulus - b) % modulus)::(flag (a > b))::tail,m⟩) (t := s)
    (Storage.step_next ?_) (by simp; omega) ?_
  · simp only [EVM.step,op5] <;> rfl
  refine Storage.first (g := 5) (b := ⟨pc+7,((((a + modulus - b) % modulus) * (flag (a > b))) % modulus)::tail,m⟩) (t := s)
    (Storage.step_next ?_) (by simp; omega) ?_
  · simp only [EVM.step,op6] <;> rfl
  rw [show ((((a + modulus - b) % modulus) * (flag (a > b))) % modulus) = a-b by
    by_cases h : a > b
    · have eq : a + modulus - b = a-b+modulus := by omega
      simp [flag,h,eq,Nat.mod_eq_of_lt (show a-b < modulus by omega)]
    · simp [flag,h,Nat.sub_eq_zero_of_le (show a ≤ b by omega)]]
  exact Storage.Path.refl _ _

def geOps : List Nat := [130, 129, 16, 144, 131, 20, 146, 80, 146, 16, 21, 22, 23]
theorem gePath (ops : At code pc geOps) (k n h l : Nat)
    (limit : tail.length ≤ 1000) :
    Storage.Plain code i e ⟨pc,k::n::h::l::tail,m⟩ s 38
      ⟨pc+13,flag (h > k ∨ h = k ∧ l ≥ n)::tail,m⟩ s := by
  rcases ops with ⟨op0,op1,op2,op3,op4,op5,op6,op7,op8,op9,op10,op11,op12,_⟩
  refine Storage.first (g := 3) (b := ⟨pc+1,h::k::n::h::l::tail,m⟩) (t := s)
    (Storage.step_next ?_) (by simp; omega) ?_
  · simp only [EVM.step,op0] <;> rfl
  refine Storage.first (g := 3) (b := ⟨pc+2,k::h::k::n::h::l::tail,m⟩) (t := s)
    (Storage.step_next ?_) (by simp; omega) ?_
  · simp only [EVM.step,op1] <;> rfl
  refine Storage.first (g := 3) (b := ⟨pc+3,(flag (k < h))::k::n::h::l::tail,m⟩) (t := s)
    (Storage.step_next ?_) (by simp; omega) ?_
  · simp only [EVM.step,op2] <;> rfl
  refine Storage.first (g := 3) (b := ⟨pc+4,k::(flag (k < h))::n::h::l::tail,m⟩) (t := s)
    (Storage.step_next ?_) (by simp; omega) ?_
  · simp only [EVM.step,op3] <;> rfl
  refine Storage.first (g := 3) (b := ⟨pc+5,h::k::(flag (k < h))::n::h::l::tail,m⟩) (t := s)
    (Storage.step_next ?_) (by simp; omega) ?_
  · simp only [EVM.step,op4] <;> rfl
  refine Storage.first (g := 3) (b := ⟨pc+6,(flag (h = k))::(flag (k < h))::n::h::l::tail,m⟩) (t := s)
    (Storage.step_next ?_) (by simp; omega) ?_
  · simp only [EVM.step,op5] <;> rfl
  refine Storage.first (g := 3) (b := ⟨pc+7,h::(flag (k < h))::n::(flag (h = k))::l::tail,m⟩) (t := s)
    (Storage.step_next ?_) (by simp; omega) ?_
  · simp only [EVM.step,op6] <;> rfl
  refine Storage.first (g := 2) (b := ⟨pc+8,(flag (k < h))::n::(flag (h = k))::l::tail,m⟩) (t := s)
    (Storage.step_next ?_) (by simp; omega) ?_
  · simp only [EVM.step,op7] <;> rfl
  refine Storage.first (g := 3) (b := ⟨pc+9,l::n::(flag (h = k))::(flag (k < h))::tail,m⟩) (t := s)
    (Storage.step_next ?_) (by simp; omega) ?_
  · simp only [EVM.step,op8] <;> rfl
  refine Storage.first (g := 3) (b := ⟨pc+10,(flag (l < n))::(flag (h = k))::(flag (k < h))::tail,m⟩) (t := s)
    (Storage.step_next ?_) (by simp; omega) ?_
  · simp only [EVM.step,op9] <;> rfl
  refine Storage.first (g := 3) (b := ⟨pc+11,(flag ((flag (l < n)) = 0))::(flag (h = k))::(flag (k < h))::tail,m⟩) (t := s)
    (Storage.step_next ?_) (by simp; omega) ?_
  · simp only [EVM.step,op10] <;> rfl
  refine Storage.first (g := 3) (b := ⟨pc+12,((flag ((flag (l < n)) = 0)) &&& (flag (h = k)))::(flag (k < h))::tail,m⟩) (t := s)
    (Storage.step_next ?_) (by simp; omega) ?_
  · simp only [EVM.step,op11] <;> rfl
  refine Storage.first (g := 3) (b := ⟨pc+13,(((flag ((flag (l < n)) = 0)) &&& (flag (h = k))) ||| (flag (k < h)))::tail,m⟩) (t := s)
    (Storage.step_next ?_) (by simp; omega) ?_
  · simp only [EVM.step,op12] <;> rfl
  rw [show (((flag ((flag (l < n)) = 0)) &&& (flag (h = k))) ||| (flag (k < h))) = flag (h > k ∨ h = k ∧ l ≥ n) by
    unfold flag
    by_cases l₁ : l < n <;> by_cases h₁ : h = k <;> by_cases k₁ : k < h <;> by_cases le : (h > k ∨ h = k ∧ l ≥ n) <;> first | omega | simp [l₁,h₁,k₁]]
  exact Storage.Path.refl _ _

def wideOps : List Nat := [95, 25, 130, 130, 9, 145, 2, 128, 130, 16, 129, 131, 3, 3, 145, 80, 144]
theorem widePath (ops : At code pc wideOps) (x y : Nat)
    (limit : tail.length ≤ 1000) :
    Storage.Plain code i e ⟨pc,x::y::tail,m⟩ s 56
      ⟨pc+17,high x y::(x*y%modulus)::tail,m⟩ s := by
  rcases ops with ⟨op0,op1,op2,op3,op4,op5,op6,op7,op8,op9,op10,op11,op12,op13,op14,op15,op16,_⟩
  refine Storage.first (g := 2) (b := ⟨pc+1,0::x::y::tail,m⟩) (t := s)
    (Storage.step_next ?_) (by simp; omega) ?_
  · simp only [EVM.step,op0] <;> rfl
  refine Storage.first (g := 3) (b := ⟨pc+2,(modulus-1-0)::x::y::tail,m⟩) (t := s)
    (Storage.step_next ?_) (by simp; omega) ?_
  · simp only [EVM.step,op1] <;> rfl
  refine Storage.first (g := 3) (b := ⟨pc+3,y::(modulus-1-0)::x::y::tail,m⟩) (t := s)
    (Storage.step_next ?_) (by simp; omega) ?_
  · simp only [EVM.step,op2] <;> rfl
  refine Storage.first (g := 3) (b := ⟨pc+4,x::y::(modulus-1-0)::x::y::tail,m⟩) (t := s)
    (Storage.step_next ?_) (by simp; omega) ?_
  · simp only [EVM.step,op3] <;> rfl
  refine Storage.first (g := 8) (b := ⟨pc+5,(if (modulus-1-0) = 0 then 0 else x*y%(modulus-1-0))::x::y::tail,m⟩) (t := s)
    (Storage.step_next ?_) (by simp; omega) ?_
  · simp only [EVM.step,op4] <;> rfl
  refine Storage.first (g := 3) (b := ⟨pc+6,y::x::(if (modulus-1-0) = 0 then 0 else x*y%(modulus-1-0))::tail,m⟩) (t := s)
    (Storage.step_next ?_) (by simp; omega) ?_
  · simp only [EVM.step,op5] <;> rfl
  refine Storage.first (g := 5) (b := ⟨pc+7,((y * x) % modulus)::(if (modulus-1-0) = 0 then 0 else x*y%(modulus-1-0))::tail,m⟩) (t := s)
    (Storage.step_next ?_) (by simp; omega) ?_
  · simp only [EVM.step,op6] <;> rfl
  refine Storage.first (g := 3) (b := ⟨pc+8,((y * x) % modulus)::((y * x) % modulus)::(if (modulus-1-0) = 0 then 0 else x*y%(modulus-1-0))::tail,m⟩) (t := s)
    (Storage.step_next ?_) (by simp; omega) ?_
  · simp only [EVM.step,op7] <;> rfl
  refine Storage.first (g := 3) (b := ⟨pc+9,(if (modulus-1-0) = 0 then 0 else x*y%(modulus-1-0))::((y * x) % modulus)::((y * x) % modulus)::(if (modulus-1-0) = 0 then 0 else x*y%(modulus-1-0))::tail,m⟩) (t := s)
    (Storage.step_next ?_) (by simp; omega) ?_
  · simp only [EVM.step,op8] <;> rfl
  refine Storage.first (g := 3) (b := ⟨pc+10,(flag ((if (modulus-1-0) = 0 then 0 else x*y%(modulus-1-0)) < ((y * x) % modulus)))::((y * x) % modulus)::(if (modulus-1-0) = 0 then 0 else x*y%(modulus-1-0))::tail,m⟩) (t := s)
    (Storage.step_next ?_) (by simp; omega) ?_
  · simp only [EVM.step,op9] <;> rfl
  refine Storage.first (g := 3) (b := ⟨pc+11,((y * x) % modulus)::(flag ((if (modulus-1-0) = 0 then 0 else x*y%(modulus-1-0)) < ((y * x) % modulus)))::((y * x) % modulus)::(if (modulus-1-0) = 0 then 0 else x*y%(modulus-1-0))::tail,m⟩) (t := s)
    (Storage.step_next ?_) (by simp; omega) ?_
  · simp only [EVM.step,op10] <;> rfl
  refine Storage.first (g := 3) (b := ⟨pc+12,(if (modulus-1-0) = 0 then 0 else x*y%(modulus-1-0))::((y * x) % modulus)::(flag ((if (modulus-1-0) = 0 then 0 else x*y%(modulus-1-0)) < ((y * x) % modulus)))::((y * x) % modulus)::(if (modulus-1-0) = 0 then 0 else x*y%(modulus-1-0))::tail,m⟩) (t := s)
    (Storage.step_next ?_) (by simp; omega) ?_
  · simp only [EVM.step,op11] <;> rfl
  refine Storage.first (g := 3) (b := ⟨pc+13,(((if (modulus-1-0) = 0 then 0 else x*y%(modulus-1-0)) + modulus - ((y * x) % modulus)) % modulus)::(flag ((if (modulus-1-0) = 0 then 0 else x*y%(modulus-1-0)) < ((y * x) % modulus)))::((y * x) % modulus)::(if (modulus-1-0) = 0 then 0 else x*y%(modulus-1-0))::tail,m⟩) (t := s)
    (Storage.step_next ?_) (by simp; omega) ?_
  · simp only [EVM.step,op12] <;> rfl
  refine Storage.first (g := 3) (b := ⟨pc+14,(((((if (modulus-1-0) = 0 then 0 else x*y%(modulus-1-0)) + modulus - ((y * x) % modulus)) % modulus) + modulus - (flag ((if (modulus-1-0) = 0 then 0 else x*y%(modulus-1-0)) < ((y * x) % modulus)))) % modulus)::((y * x) % modulus)::(if (modulus-1-0) = 0 then 0 else x*y%(modulus-1-0))::tail,m⟩) (t := s)
    (Storage.step_next ?_) (by simp; omega) ?_
  · simp only [EVM.step,op13] <;> rfl
  refine Storage.first (g := 3) (b := ⟨pc+15,(if (modulus-1-0) = 0 then 0 else x*y%(modulus-1-0))::((y * x) % modulus)::(((((if (modulus-1-0) = 0 then 0 else x*y%(modulus-1-0)) + modulus - ((y * x) % modulus)) % modulus) + modulus - (flag ((if (modulus-1-0) = 0 then 0 else x*y%(modulus-1-0)) < ((y * x) % modulus)))) % modulus)::tail,m⟩) (t := s)
    (Storage.step_next ?_) (by simp; omega) ?_
  · simp only [EVM.step,op14] <;> rfl
  refine Storage.first (g := 2) (b := ⟨pc+16,((y * x) % modulus)::(((((if (modulus-1-0) = 0 then 0 else x*y%(modulus-1-0)) + modulus - ((y * x) % modulus)) % modulus) + modulus - (flag ((if (modulus-1-0) = 0 then 0 else x*y%(modulus-1-0)) < ((y * x) % modulus)))) % modulus)::tail,m⟩) (t := s)
    (Storage.step_next ?_) (by simp; omega) ?_
  · simp only [EVM.step,op15] <;> rfl
  refine Storage.first (g := 3) (b := ⟨pc+17,(((((if (modulus-1-0) = 0 then 0 else x*y%(modulus-1-0)) + modulus - ((y * x) % modulus)) % modulus) + modulus - (flag ((if (modulus-1-0) = 0 then 0 else x*y%(modulus-1-0)) < ((y * x) % modulus)))) % modulus)::((y * x) % modulus)::tail,m⟩) (t := s)
    (Storage.step_next ?_) (by simp; omega) ?_
  · simp only [EVM.step,op16] <;> rfl
  rw [Nat.mul_comm y x]
  exact Storage.Path.refl _ _

end FormalEVM.EVM.Wide

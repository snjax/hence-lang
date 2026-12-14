import Block
import FormalEVM.EVM.Wide
import FormalEVM.Stable.Code

/-! Eight in-place instances of the 512-bit product in the Stable runtime. -/
namespace FormalEVM.Bridge
open FormalEVM.EVM

def productSites : List Nat := [745,894,1370,1406,1476,1504,1523,1547]

private def ProductAt (code : Bytes) (pc : Nat) : Prop :=
  code[pc]? = some 0x5f ∧
  code[pc+1]? = some 0x19 ∧
  code[pc+2]? = some 0x82 ∧
  code[pc+3]? = some 0x82 ∧
  code[pc+4]? = some 0x09 ∧
  code[pc+5]? = some 0x91 ∧
  code[pc+6]? = some 0x02 ∧
  code[pc+7]? = some 0x80 ∧
  code[pc+8]? = some 0x82 ∧
  code[pc+9]? = some 0x10 ∧
  code[pc+10]? = some 0x90 ∧
  code[pc+11]? = some 0x80 ∧
  code[pc+12]? = some 0x92 ∧
  code[pc+13]? = some 0x03 ∧
  code[pc+14]? = some 0x03

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem sites {pc : Nat} (hit : pc ∈ productSites) : ProductAt Stable.code pc := by
  simp only [productSites,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

set_option maxHeartbeats 2000000 in
private theorem productBlock {code : Bytes} {pc x y : Nat} {tail : List Nat} {m : Bytes}
    (i : Input) (ops : ProductAt code pc) (bound : tail.length ≤ 1019) :
    Block code i ⟨pc,x::y::tail,m⟩ 15 51
      ⟨pc+15,Wide.high x y::x*y%modulus::tail,m⟩ := by
  obtain ⟨o0,o1,o2,o3,o4,o5,o6,o7,o8,o9,o10,o11,o12,o13,o14⟩ := ops
  let q := modulus-1
  let mm := x*y%q
  let lo := y*x%modulus
  let carry := flag (mm < lo)
  let d := (mm + modulus - lo) % modulus
  let hi := (d + modulus - carry) % modulus
  refine Block.cons (g := 2) (tail := 49) (n := 14) (b := ⟨pc+1,0::x::y::tail,m⟩)
    ⟨_,_,.push0,o0,by simp⟩ ?_ (by simp; omega) ?_
  · unfold step
    dsimp only
    rw [o0]
    rfl
  refine Block.cons (g := 3) (tail := 46) (n := 13) (b := ⟨pc+2,q::x::y::tail,m⟩)
    ⟨_,_,.invert,o1,by simp⟩ ?_ (by simp; omega) ?_
  · unfold step
    dsimp only
    rw [o1]
    rfl
  refine Block.cons (g := 3) (tail := 43) (n := 12) (b := ⟨pc+3,y::q::x::y::tail,m⟩)
    ⟨_,_,.dup3,o2,by simp⟩ ?_ (by simp; omega) ?_
  · unfold step
    dsimp only
    rw [o2]
    rfl
  refine Block.cons (g := 3) (tail := 40) (n := 11) (b := ⟨pc+4,x::y::q::x::y::tail,m⟩)
    ⟨_,_,.dup3,o3,by simp⟩ ?_ (by simp; omega) ?_
  · unfold step
    dsimp only
    rw [o3]
    rfl
  refine Block.cons (g := 8) (tail := 32) (n := 10) (b := ⟨pc+5,mm::x::y::tail,m⟩)
    ⟨_,_,.ternary,o4,by simp⟩ ?_ (by simp; omega) ?_
  · unfold step
    dsimp only
    rw [o4]
    rfl
  refine Block.cons (g := 3) (tail := 29) (n := 9) (b := ⟨pc+6,y::x::mm::tail,m⟩)
    ⟨_,_,.swap2,o5,by simp⟩ ?_ (by simp; omega) ?_
  · unfold step
    dsimp only
    rw [o5]
    rfl
  refine Block.cons (g := 5) (tail := 24) (n := 8) (b := ⟨pc+7,lo::mm::tail,m⟩)
    ⟨_,_,.mul,o6,by simp⟩ ?_ (by simp; omega) ?_
  · unfold step
    dsimp only
    rw [o6]
    rfl
  refine Block.cons (g := 3) (tail := 21) (n := 7) (b := ⟨pc+8,lo::lo::mm::tail,m⟩)
    ⟨_,_,.dup1,o7,by simp⟩ ?_ (by simp; omega) ?_
  · unfold step
    dsimp only
    rw [o7]
    rfl
  refine Block.cons (g := 3) (tail := 18) (n := 6) (b := ⟨pc+9,mm::lo::lo::mm::tail,m⟩)
    ⟨_,_,.dup3,o8,by simp⟩ ?_ (by simp; omega) ?_
  · unfold step
    dsimp only
    rw [o8]
    rfl
  refine Block.cons (g := 3) (tail := 15) (n := 5) (b := ⟨pc+10,carry::lo::mm::tail,m⟩)
    ⟨_,_,.lt,o9,by simp⟩ ?_ (by simp; omega) ?_
  · unfold step
    dsimp only
    rw [o9]
    rfl
  refine Block.cons (g := 3) (tail := 12) (n := 4) (b := ⟨pc+11,lo::carry::mm::tail,m⟩)
    ⟨_,_,.swap1,o10,by simp⟩ ?_ (by simp; omega) ?_
  · unfold step
    dsimp only
    rw [o10]
    rfl
  refine Block.cons (g := 3) (tail := 9) (n := 3) (b := ⟨pc+12,lo::lo::carry::mm::tail,m⟩)
    ⟨_,_,.dup1,o11,by simp⟩ ?_ (by simp; omega) ?_
  · unfold step
    dsimp only
    rw [o11]
    rfl
  refine Block.cons (g := 3) (tail := 6) (n := 2) (b := ⟨pc+13,mm::lo::carry::lo::tail,m⟩)
    ⟨_,_,.swap3,o12,by simp⟩ ?_ (by simp; omega) ?_
  · unfold step
    dsimp only
    rw [o12]
    rfl
  refine Block.cons (g := 3) (tail := 3) (n := 1) (b := ⟨pc+14,d::carry::lo::tail,m⟩)
    ⟨_,_,.sub,o13,by simp⟩ ?_ (by simp; omega) ?_
  · unfold step
    dsimp only
    rw [o13]
    rfl
  refine Block.cons (g := 3) (tail := 0) (n := 0) (b := ⟨pc+15,hi::lo::tail,m⟩)
    ⟨_,_,.sub,o14,by simp⟩ ?_ (by simp; omega) ?_
  · unfold step
    dsimp only
    rw [o14]
    rfl
  have low : lo = x*y%modulus := by unfold lo; rw [Nat.mul_comm y]
  have high : hi = Wide.high x y := by unfold hi d carry; rw [low]; rfl
  rw [high,low]
  exact .refl _

set_option maxRecDepth 16000 in
theorem stableProduct {pc x y : Nat} {tail : List Nat} {m : Bytes} (i : Input)
    {s : Ethereum.State} (installed : image s = Stable.code)
    (hit : pc ∈ productSites) (start : frame s = ⟨pc,x::y::tail,m⟩)
    (bound : tail.length ≤ 1019) :
    Simulates Stable.code i ⟨pc,x::y::tail,m⟩ 15 51
      ⟨pc+15,x*y/modulus::x*y%modulus::tail,m⟩ s := by
  have fits (w : Nat) (mem : w ∈ (frame s).stack) : w < modulus := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
    exact Word.fits a
  rw [← Wide.high_eq (fits x (by rw [start]; simp)) (fits y (by rw [start]; simp))]
  exact (productBlock i (sites hit) bound).transfer (by decide +kernel) installed start

end FormalEVM.Bridge

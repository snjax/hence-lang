import FormalEVM.Stable.Call
import FormalEVM.Proof.MemOps
import FormalEVM.V1.Memory

namespace FormalEVM.Stable.Batch
open EVM
open World (Address)

def pull (sender pool asset : Address) (n : Nat) (dest : Nat)
    (stack : List Nat) (scratch : Bytes) : Transfer :=
  ⟨asset,⟨true,sender,pool,n,0⟩,dest,stack,scratch⟩

def seedA (sender pool : Address) (n : Nat) :=
  pull sender pool 30 (n*10^12) 404 [n*10^12] []

def seedB (sender pool : Address) (n : Nat) :=
  pull sender pool 40 n 435 [n*10^12] []

def seedC (sender pool : Address) (n : Nat) :=
  pull sender pool 50 n 460 [n*10^12] []

def collect (sender pool asset : Address) (dx : Nat) (m : Bytes) :=
  pull sender pool asset dx 1169 [] (m.drop 128)

def send (sender pool asset : Address) (dx dy : Nat) (m : Bytes) : Transfer :=
  ⟨asset,⟨false,sender,pool,dy,dx⟩,1202,[],m.drop 128⟩

variable {sender pool asset : Address} {n dx dy : Nat} {m : Bytes}

theorem va : (seedA sender pool n).Valid := by
  refine ⟨rfl,by change 1 ≤ 5; decide,?_⟩
  rw [destinations]; change 404 ∈ _; decide
theorem vb : (seedB sender pool n).Valid := by
  refine ⟨rfl,by change 1 ≤ 5; decide,?_⟩
  rw [destinations]; change 435 ∈ _; decide
theorem vc : (seedC sender pool n).Valid := by
  refine ⟨rfl,by change 1 ≤ 5; decide,?_⟩
  rw [destinations]; change 460 ∈ _; decide
theorem vin (aligned : m.length % 32 = 0) : (collect sender pool asset dx m).Valid := by
  refine ⟨?_,by change 0 ≤ 5; decide,?_⟩
  · change (m.drop 128).length % 32 = 0; rw [List.length_drop]; omega
  · rw [destinations]; change 1169 ∈ _; decide
theorem vout (aligned : m.length % 32 = 0) : (send sender pool asset dx dy m).Valid := by
  refine ⟨?_,by change 0 ≤ 5; decide,?_⟩
  · change (m.drop 128).length % 32 = 0; rw [List.length_drop]; omega
  · rw [destinations]; change 1202 ∈ _; decide

variable {pc v : Nat} {xs : List Nat} {i : Input}

theorem push4 (op : (code[pc]?.getD 0).toNat = 0x63)
    (bytes : EVM.read 4 (code.drop (pc+1)) = v) :
    step code i ⟨pc,xs,m⟩ = .next 3 ⟨pc+5,v::xs,m⟩ := by
  simp only [step,op]
  rw [←bytes]; rfl

theorem push5 (op : (code[pc]?.getD 0).toNat = 0x64)
    (bytes : EVM.read 5 (code.drop (pc+1)) = 10^12) :
    step code i ⟨pc,xs,m⟩ = .next 3 ⟨pc+6,10^12::xs,m⟩ := by
  simp only [step,op]
  rw [←bytes]; rfl

theorem enter (op : (code[pc]?.getD 0).toNat = 0x56) :
    step code i ⟨pc,529::xs,m⟩ = .next 8 ⟨529,xs,m⟩ := by
  have dest : 529 ∈ jumpdests code := by rw [destinations]; decide
  simp only [step,op,dest,↓reduceIte]

theorem tail {left : Bytes} (len : left.length = 128) {off : Nat} (lo : 128 ≤ off) :
    (left ++ m.drop 128).drop off = m.drop off := by
  rw [show off = 128+(off-128) by omega,←List.drop_drop,←len,List.drop_left,List.drop_drop]

theorem storeWord {m' : Bytes} {offset n g : Nat} (op : (code[pc]?.getD 0).toNat = 0x52)
    (len : m.length = n) (price : 3 + (memCost (offset+32) - memCost n) = g)
    (data : put m offset (write 32 v) = m') :
    step code i ⟨pc,offset::v::xs,m⟩ = .next g ⟨pc+1,xs,m'⟩ := by
  simp only [step,op,expand,len,data]
  rw [←price]; rfl

end FormalEVM.Stable.Batch

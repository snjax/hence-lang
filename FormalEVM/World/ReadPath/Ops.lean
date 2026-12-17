import FormalEVM.World.ReadPath
import FormalEVM.IR.Dispatch

/-! Stack transformers for straight-line spans. These rules are proved
    for any opcode location. Concrete programs supply each opcode and
    immediate in a separate, closed check. -/
namespace FormalEVM.World.Execution.ReadPath
open EVM
variable {c : Bytes} {d : Snapshot} {pc : Nat} {xs : List Nat} {m : Bytes}
  {x y z a b e f g r : Nat}

theorem dest (op : (c[pc]?.getD 0).toNat = 0x5b) (room : (xs).length ≤ 1024) :
    ReadPath c d ⟨pc,xs,m⟩ 1 ⟨pc+1,xs,m⟩ :=
  one (by simp only [EVM.step,op] <;> rfl) ⟨by decide,room⟩

theorem pop (op : (c[pc]?.getD 0).toNat = 0x50) (room : (xs).length ≤ 1024) :
    ReadPath c d ⟨pc,x::xs,m⟩ 2 ⟨pc+1,xs,m⟩ :=
  one (by simp only [EVM.step,op] <;> rfl) ⟨by decide,room⟩

theorem size (op : (c[pc]?.getD 0).toNat = 0x36) (room : (d.input.data.length::xs).length ≤ 1024) :
    ReadPath c d ⟨pc,xs,m⟩ 2 ⟨pc+1,d.input.data.length::xs,m⟩ :=
  one (by simp only [EVM.step,op] <;> rfl) ⟨by decide,room⟩

theorem value (op : (c[pc]?.getD 0).toNat = 0x34) (room : (d.input.value::xs).length ≤ 1024) :
    ReadPath c d ⟨pc,xs,m⟩ 2 ⟨pc+1,d.input.value::xs,m⟩ :=
  one (by simp only [EVM.step,op] <;> rfl) ⟨by decide,room⟩

theorem arg (op : (c[pc]?.getD 0).toNat = 0x35) (room : (EVM.read 32 (d.input.data.drop x)::xs).length ≤ 1024) :
    ReadPath c d ⟨pc,x::xs,m⟩ 3 ⟨pc+1,EVM.read 32 (d.input.data.drop x)::xs,m⟩ :=
  one (by simp only [EVM.step,op] <;> rfl) ⟨by decide,room⟩

theorem zero (op : (c[pc]?.getD 0).toNat = 0x5f) (room : (0::xs).length ≤ 1024) :
    ReadPath c d ⟨pc,xs,m⟩ 2 ⟨pc+1,0::xs,m⟩ :=
  one (by simp only [EVM.step,op] <;> rfl) ⟨by decide,room⟩

theorem iszero (op : (c[pc]?.getD 0).toNat = 0x15) (room : (flag (x = 0)::xs).length ≤ 1024) :
    ReadPath c d ⟨pc,x::xs,m⟩ 3 ⟨pc+1,flag (x = 0)::xs,m⟩ :=
  one (by simp only [EVM.step,op] <;> rfl) ⟨by decide,room⟩

theorem eq (op : (c[pc]?.getD 0).toNat = 0x14) (room : (flag (x = y)::xs).length ≤ 1024) :
    ReadPath c d ⟨pc,x::y::xs,m⟩ 3 ⟨pc+1,flag (x = y)::xs,m⟩ :=
  one (by simp only [EVM.step,op] <;> rfl) ⟨by decide,room⟩

theorem lt (op : (c[pc]?.getD 0).toNat = 0x10) (room : (flag (x < y)::xs).length ≤ 1024) :
    ReadPath c d ⟨pc,x::y::xs,m⟩ 3 ⟨pc+1,flag (x < y)::xs,m⟩ :=
  one (by simp only [EVM.step,op] <;> rfl) ⟨by decide,room⟩

theorem gt (op : (c[pc]?.getD 0).toNat = 0x11) (room : (flag (x > y)::xs).length ≤ 1024) :
    ReadPath c d ⟨pc,x::y::xs,m⟩ 3 ⟨pc+1,flag (x > y)::xs,m⟩ :=
  one (by simp only [EVM.step,op] <;> rfl) ⟨by decide,room⟩

theorem shr (op : (c[pc]?.getD 0).toNat = 0x1c) (room : ((y >>> x)::xs).length ≤ 1024) :
    ReadPath c d ⟨pc,x::y::xs,m⟩ 3 ⟨pc+1,(y >>> x)::xs,m⟩ :=
  one (by simp only [EVM.step,op] <;> rfl) ⟨by decide,room⟩

theorem lor (op : (c[pc]?.getD 0).toNat = 0x17) (room : ((x ||| y)::xs).length ≤ 1024) :
    ReadPath c d ⟨pc,x::y::xs,m⟩ 3 ⟨pc+1,(x ||| y)::xs,m⟩ :=
  one (by simp only [EVM.step,op] <;> rfl) ⟨by decide,room⟩

theorem sub (op : (c[pc]?.getD 0).toNat = 0x03) (room : (((x+modulus-y)%modulus)::xs).length ≤ 1024) :
    ReadPath c d ⟨pc,x::y::xs,m⟩ 3 ⟨pc+1,((x+modulus-y)%modulus)::xs,m⟩ :=
  one (by simp only [EVM.step,op] <;> rfl) ⟨by decide,room⟩

theorem swap (op : (c[pc]?.getD 0).toNat = 0x90) (room : (y::x::xs).length ≤ 1024) :
    ReadPath c d ⟨pc,x::y::xs,m⟩ 3 ⟨pc+1,y::x::xs,m⟩ :=
  one (by simp only [EVM.step,op] <;> rfl) ⟨by decide,room⟩

theorem dup1 (op : (c[pc]?.getD 0).toNat = 0x80) (room : (x::x::xs).length ≤ 1024) :
    ReadPath c d ⟨pc,x::xs,m⟩ 3 ⟨pc+1,x::x::xs,m⟩ :=
  one (by simp only [EVM.step,op] <;> rfl) ⟨by decide,room⟩

theorem dup2 (op : (c[pc]?.getD 0).toNat = 0x81) (room : (y::x::y::xs).length ≤ 1024) :
    ReadPath c d ⟨pc,x::y::xs,m⟩ 3 ⟨pc+1,y::x::y::xs,m⟩ :=
  one (by simp only [EVM.step,op] <;> rfl) ⟨by decide,room⟩

theorem dup3 (op : (c[pc]?.getD 0).toNat = 0x82) (room : (z::x::y::z::xs).length ≤ 1024) :
    ReadPath c d ⟨pc,x::y::z::xs,m⟩ 3 ⟨pc+1,z::x::y::z::xs,m⟩ :=
  one (by simp only [EVM.step,op] <;> rfl) ⟨by decide,room⟩

theorem dup5 (op : (c[pc]?.getD 0).toNat = 0x84) (room : (b::x::y::z::a::b::xs).length ≤ 1024) :
    ReadPath c d ⟨pc,x::y::z::a::b::xs,m⟩ 3 ⟨pc+1,b::x::y::z::a::b::xs,m⟩ :=
  one (by simp only [EVM.step,op] <;> rfl) ⟨by decide,room⟩

theorem dup6 (op : (c[pc]?.getD 0).toNat = 0x85) (room : (e::x::y::z::a::b::e::xs).length ≤ 1024) :
    ReadPath c d ⟨pc,x::y::z::a::b::e::xs,m⟩ 3 ⟨pc+1,e::x::y::z::a::b::e::xs,m⟩ :=
  one (by simp only [EVM.step,op] <;> rfl) ⟨by decide,room⟩

theorem dup9 (op : (c[pc]?.getD 0).toNat = 0x88) (room : (r::x::y::z::a::b::e::f::g::r::xs).length ≤ 1024) :
    ReadPath c d ⟨pc,x::y::z::a::b::e::f::g::r::xs,m⟩ 3 ⟨pc+1,r::x::y::z::a::b::e::f::g::r::xs,m⟩ :=
  one (by simp only [EVM.step,op] <;> rfl) ⟨by decide,room⟩

/-- Replay PUSH1 through PUSH32, checking both the tag and the literal bytes. -/
theorem pushWord (w v : Nat) (size : 0 < w ∧ w ≤ 32)
    (op : (c[pc]?.getD 0).toNat = 95+w)
    (arg : EVM.read w (c.drop (pc+1)) = v) (room : xs.length < 1024) :
    ReadPath c d ⟨pc,xs,m⟩ 3 ⟨pc+1+w,v::xs,m⟩ := by
  refine one ?_ ⟨by decide,room⟩
  have wd : width (95+w) = w := by unfold width; split <;> omega
  unfold EVM.step; dsimp only; rw [op]
  split
  all_goals first | omega | simp only [wd,size.1,arg,↓reduceIte]

theorem push1 (v : Nat) (op : (c[pc]?.getD 0).toNat = 0x60)
    (arg : EVM.read 1 (c.drop (pc+1)) = v) (room : xs.length < 1024) :
    ReadPath c d ⟨pc,xs,m⟩ 3 ⟨pc+2,v::xs,m⟩ :=
  one (Proof.Steps.push1 op arg) ⟨by decide,room⟩

theorem push2 (v : Nat) (op : (c[pc]?.getD 0).toNat = 0x61)
    (arg : EVM.read 2 (c.drop (pc+1)) = v) (room : xs.length < 1024) :
    ReadPath c d ⟨pc,xs,m⟩ 3 ⟨pc+3,v::xs,m⟩ :=
  one (IR.Region.push2 op arg) ⟨by decide,room⟩

theorem push3 (v : Nat) (op : (c[pc]?.getD 0).toNat = 0x62)
    (arg : EVM.read 3 (c.drop (pc+1)) = v) (room : xs.length < 1024) :
    ReadPath c d ⟨pc,xs,m⟩ 3 ⟨pc+4,v::xs,m⟩ :=
  one (by simp only [EVM.step,op]; rw [← arg]; rfl) ⟨by decide,room⟩

theorem push4 (v : Nat) (op : (c[pc]?.getD 0).toNat = 0x63)
    (arg : EVM.read 4 (c.drop (pc+1)) = v) (room : xs.length < 1024) :
    ReadPath c d ⟨pc,xs,m⟩ 3 ⟨pc+5,v::xs,m⟩ :=
  one (Proof.Steps.push4 op arg) ⟨by decide,room⟩

end FormalEVM.World.Execution.ReadPath

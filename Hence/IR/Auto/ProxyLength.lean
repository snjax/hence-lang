import Hence.IR.Auto.ProxyWidths
import Hence.IR.Checked.Plain
import Hence.IR.Region.Entry

/-! A relocatable calldata length block. Run it after routing upgrade().
    With stack [0,returnWidth], DUP1 PUSH0 PUSH0 CALLDATACOPY then leaves
    [length,0,returnWidth] for the delegate arguments. Reserve four free
    stack slots. The caller retains the original calldata and value. -/
namespace Hence.IR.Auto.ProxyWidths.Block
open EVM Region

variable {c mem : Bytes} {i : Input} {pc : Nat} {xs : List Nat} {t : Table}

-- Use the existing open-stack ABI steps, supplemented by MUL and BYTE.
private theorem multiply {a b : Nat} (h : (c[pc]?.getD 0).toNat = 2) :
    step c i ⟨pc,a::b::xs,mem⟩ = .next 5 ⟨pc+1,(a*b % modulus)::xs,mem⟩ := by
  unfold step
  rw [h]; rfl

private theorem pickByte {a b : Nat} (h : (c[pc]?.getD 0).toNat = 0x1a) :
    step c i ⟨pc,a::b::xs,mem⟩ = .next 3 ⟨pc+1,byteAt a b::xs,mem⟩ := by
  unfold step
  rw [h]; rfl

local macro "tick " h:term:max : tactic =>
  `(tactic| refine Path.first $h (by simp only [List.length_cons]; omega) ?_)

private def clamp : List Insn :=
  [.op 0x80,.op 0x36,.op 0x10,.op 0x81,.op 0x36,.op 0x18,.op 0x02,.op 0x18]

private theorem limit {w : Nat} (h : sees c pc clamp = true) (hw : w < modulus)
    (room : xs.length + 4 ≤ 1024) :
    Path c i ⟨pc,w::xs,mem⟩ 24 ⟨pc+8,min i.data.length w::xs,mem⟩ := by
  simp only [clamp,sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨a,b,d,e,f,g,k,l,_⟩ := h
  have pick : (i.data.length ^^^ w) * flag (i.data.length < w) % modulus ^^^ w =
      min i.data.length w := by
    by_cases h : i.data.length < w
    · rw [flag,ite_eq_left h,Nat.mul_one,Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (Nat.lt_trans h hw) hw),
          Nat.xor_assoc,Nat.min_eq_left (Nat.le_of_lt h)]
      simp
    · simp [flag,h,Nat.min_eq_right (Nat.le_of_not_gt h)]
  rw [← pick]
  tick (Entry.op80 a)
  tick (Entry.op36 b)
  tick (Entry.op10 d)
  tick (Entry.op81 e)
  tick (Entry.op36 f)
  tick (Entry.op18 g)
  tick (multiply k)
  tick (Entry.op18 l)
  exact .refl _

private def lookup (t : Table) (c : Bytes) (pc : Nat) : Bool :=
  sees c pc [.lit 32 (read 32 t.data),.op 0x5f,.op 0x35] &&
  match t.mode with
  | .high => sees c (pc+35) [.lit 1 251,.op 0x1c,.op 0x1a]
  | .shift n => t.mode.supported &&
    sees c (pc+35) [.lit 1 (224+n),.op 0x1c,.lit 1 31,.op 0x16,.op 0x1a]

private def lookupFee : Index → Nat
  | .high => 17
  | _ => 23

private def lookupSize : Index → Nat
  | .high => 39
  | _ => 42

private theorem lookupPath (ok : lookup t c pc = true) (room : xs.length + 4 ≤ 1024) :
    Path c i ⟨pc,xs,mem⟩ (lookupFee t.mode)
      ⟨pc + lookupSize t.mode,t.width (read 4 i.data)::xs,mem⟩ := by
  obtain ⟨head,index⟩ := Bool.and_eq_true_iff.mp ok
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at head
  obtain ⟨⟨p,v⟩,z,x,_⟩ := head
  have start : Path c i ⟨pc,xs,mem⟩ 8 ⟨pc+35,read 32 i.data::read 32 t.data::xs,mem⟩ := by
    tick (Checked.pushWide (n := 32) (by decide) p v)
    tick (Entry.op5f z)
    tick (Entry.op35 x)
    exact .refl _
  unfold Table.width
  cases mode : t.mode <;> rw [mode] at index
  case high =>
    simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at index
    obtain ⟨⟨a,b⟩,d,e,_⟩ := index
    refine start.trans (extra := 9) ?_
    tick (Proof.Steps.push1 a b)
    tick (Entry.op1c d)
    tick (pickByte e)
    rw [Index.index,← EVM.selector,← Nat.shiftRight_add]
    exact .refl _
  case shift n =>
    have index := (Bool.and_eq_true_iff.mp index).2
    simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at index
    obtain ⟨⟨a,b⟩,d,⟨e,f⟩,g,k,_⟩ := index
    refine start.trans (extra := 15) ?_
    tick (Proof.Steps.push1 a b)
    tick (Entry.op1c d)
    tick (Proof.Steps.push1 e f)
    tick (Entry.op16 g)
    tick (pickByte k)
    rw [Nat.shiftRight_add,EVM.selector]
    exact .refl _

/-- Check this block at its actual PC. Table.check separately ties the word to
    both interfaces. No address or jump destination is built into this block. -/
def check (t : Table) (c : Bytes) (pc : Nat) : Bool :=
  t.data.length == 32 && lookup t c pc && sees c (pc + lookupSize t.mode) clamp

def fee (t : Table) := lookupFee t.mode + 24
def size (t : Table) := lookupSize t.mode + 8

theorem path (ok : check t c pc = true) (room : xs.length + 4 ≤ 1024) (i : Input) :
    Path c i ⟨pc,xs,mem⟩ (fee t) ⟨pc + size t,(t.forward i.data).length::xs,mem⟩ := by
  simp only [check,Bool.and_eq_true] at ok
  rw [size,← Nat.add_assoc,Table.length]
  refine (lookupPath ok.1.2 room).trans (limit ok.2 ?_ room)
  unfold Table.width byteAt
  split
  · exact Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 256)) (by decide)
  · decide

theorem suffix {a b : DSL.Contract} {m : DSL.Method} (ok : check t c pc = true)
    (valid : t.check a b = true) (memMethod : m ∈ a.methods ∨ m ∈ b.methods)
    (hit : Region.sig i = methodID m.toSignature.canonical)
    (full : StaticABI.size m ≤ i.data.length) (room : xs.length + 4 ≤ 1024) (ys : Bytes) :
    Path c {i with data := i.data ++ ys} ⟨pc,xs,mem⟩ (fee t)
      ⟨pc + size t,(t.forward i.data).length::xs,mem⟩ := by
  rw [← Table.complete valid memMethod hit full ys]
  exact path ok room _

end Hence.IR.Auto.ProxyWidths.Block

import FormalEVM.IR.Auto.Batch.Data
import FormalEVM.IR.Auto.Parameter.Entry

namespace FormalEVM.IR.Auto.Batch
open EVM Region
open Parameter (push2)
open Proof.Inventory.Boot (copyFee)

def denial := 11

/-- Strict constructors require exact arity. Prefix constructors ignore any
    extra bytes after the fixed ABI words, including partial words. -/
abbrev acceptsSize (allowSuffix : Bool) (expected actual : Nat) : Prop :=
  if allowSuffix then expected ≤ actual else actual = expected

theorem acceptsSize.add {b : Bool} {k n m : Nat} :
    acceptsSize b (k+n) (k+m) ↔ acceptsSize b n m := by
  cases b <;> simp [acceptsSize]

def head (n : Nat) (allowSuffix := false) : List Insn :=
  [.lit 2 n,.op 0x38,.op (if allowSuffix then 0x10 else 0x18),.op 0x34,
    .op 0x17,.op 0x15,.lit 1 15,.op 0x57]

def loader (n src : Nat) : List Insn :=
  [.op 0x5b,.lit 2 n,.lit 2 src,.op 0x5f,.op 0x39]

def loadFee (n : Nat) := 1 + (3 + (3 + (2 + copyFee n)))

variable {c : Bytes} {pc n src : Nat} {i : Input}

/-- The revert block is at byte 11 even for large constructors, so each
    guard fits a PUSH1 destination. No parameter count is baked in. -/
theorem entry {allowSuffix : Bool} (ok : sees c 0 (head n allowSuffix) = true)
    (target : 15 ∈ jumpdests c) (v : Nat) :
    Path c ⟨[],v⟩ {} 29 ⟨if v = 0 ∧ acceptsSize allowSuffix n c.length then 15 else denial,[],[]⟩ := by
  simp only [head,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨a,b⟩,sz,diff,pay,combo,inv,⟨d,j⟩,cond,_⟩ := ok
  refine Path.first (g := 3) (b := ⟨3,[n],[]⟩) (push2 a b) (by simp) ?_
  refine Path.first (g := 2) (b := ⟨4,[c.length,n],[]⟩) ?_ (by simp) ?_
  · simp only [step,sz]
  let mismatch := if allowSuffix then flag (c.length < n) else c.length ^^^ n
  refine Path.first (g := 3) (b := ⟨5,[mismatch],[]⟩) ?_ (by simp) ?_
  · cases allowSuffix <;> simp only [step,diff,mismatch,Bool.false_eq_true,↓reduceIte]
  refine Path.first (g := 2) (b := ⟨6,[v,mismatch],[]⟩) ?_ (by simp) ?_
  · simp only [step,pay]
  let x := v ||| mismatch
  refine Path.first (g := 3) (b := ⟨7,[x],[]⟩) ?_ (by simp) ?_
  · simp only [step,combo,x]
  refine Path.first (g := 3) (b := ⟨8,[flag (x = 0)],[]⟩) ?_ (by simp) ?_
  · simp only [step,inv]
  refine Path.first (g := 3) (b := ⟨10,[15,flag (x = 0)],[]⟩)
    (Proof.Steps.push1 d j) (by simp) ?_
  refine Path.first (g := 10) ?_ (by simp) (.refl _)
  rw [Proof.Steps.conditional cond target]
  have test : mismatch = 0 ↔ acceptsSize allowSuffix n c.length := by
    cases allowSuffix <;> simp [mismatch,acceptsSize,Proof.xor_zero,flag]
  simp [x,Nat.or_eq_zero_iff,test,flag,denial] <;> split <;> split <;> simp_all

theorem loadPrefix {m : Bytes} (ok : sees c 15 (loader n src) = true)
    (suffix : (c.drop src).take n = m) (size : m.length = n) :
    Path c i ⟨15,[],[]⟩ (loadFee n) ⟨24,[],m⟩ := by
  subst n
  simp only [loader,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨dest,⟨a,b⟩,⟨w,d⟩,z,op,_⟩ := ok
  have copied : put [] 0 (slice c src m.length) = m := by simp [put,slice,suffix]
  refine Path.cons (g := 1) (b := ⟨16,[],[]⟩) ?_ (by simp) ?_
  · simp only [step,dest]
  refine Path.cons (g := 3) (b := ⟨19,[m.length],[]⟩) (push2 a b) (by simp) ?_
  refine Path.cons (g := 3) (b := ⟨22,[src,m.length],[]⟩) (push2 w d) (by simp) ?_
  refine Path.cons (g := 2) (b := ⟨23,[0,src,m.length],[]⟩) ?_ (by simp) ?_
  · simp only [step,z]
  refine Path.cons (g := copyFee m.length) ?_ ⟨by unfold copyFee; omega,by simp⟩ (.refl _)
  simp only [step,op,copied]
  rfl

theorem load {m : Bytes} (ok : sees c 15 (loader n src) = true)
    (suffix : c.drop src = m) (size : m.length = n) :
    Path c i ⟨15,[],[]⟩ (loadFee n) ⟨24,[],m⟩ :=
  loadPrefix ok (by rw [suffix,←size,List.take_length]) size

def fetch (off : Nat) : List Insn := [.lit 2 off,.op 0x51]

theorem fetchOn {m : Bytes} (stack : List Nat) (depth : stack.length < 1024) (ok : sees c pc (fetch n) = true) (fit : n+32 ≤ m.length) :
    Path c i ⟨pc,stack,m⟩ 6 ⟨pc+4,read 32 (m.drop n)::stack,m⟩ := by
  simp only [fetch,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨a,b⟩,rd,_⟩ := ok
  have lim : 32 ≤ (m.drop n).length := by rw [List.length_drop]; omega
  have back : put m n (slice m n 32) = m := by
    have size : ((m.drop n).take 32).length = 32 := by rw [List.length_take,Nat.min_eq_left lim]
    have shared : slice m n 32 = (m.drop n).take 32 := by simp only [slice,size]; simp
    have nonempty : ((m.drop n).take 32).isEmpty = false := by
      simp; omega
    rw [put,shared,nonempty,size]
    have first : slice m 0 n = m.take n := by simp [slice,show n ≤ m.length by omega]
    simp only [first,Bool.false_eq_true,↓reduceIte,List.append_assoc,← List.drop_drop,
      List.take_append_drop]
  have le : words (n+32) ≤ words m.length := by simp only [words]; omega
  have fee : memCost (n+32) ≤ memCost m.length :=
    Nat.add_le_add (Nat.mul_le_mul_left _ le) (Nat.div_le_div_right (Nat.pow_le_pow_left le _))
  have free : expand m n 32 = 0 := Nat.sub_eq_zero_of_le fee
  refine Path.first (g := 3) (b := ⟨pc+3,n::stack,m⟩) (push2 a b) (by simp; omega) ?_
  refine Path.first (g := 3) ?_ (by simp; omega) (.refl _)
  simp only [step,rd,back,free,Nat.add_zero]

theorem fetchAt {m : Bytes} (ok : sees c pc (fetch n) = true) (fit : n+32 ≤ m.length) :
    Path c i ⟨pc,[],m⟩ 6 ⟨pc+4,[read 32 (m.drop n)],m⟩ :=
  fetchOn [] (by decide) ok fit

end FormalEVM.IR.Auto.Batch

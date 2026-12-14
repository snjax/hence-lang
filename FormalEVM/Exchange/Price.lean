import FormalEVM.Exchange.PriceBlocks

namespace FormalEVM.Exchange.Price
open EVM DSL.Exchange IR.Region
set_option maxHeartbeats 900000

def size (dest : Nat) := if dest = 0 then 0 else if dest < 256 then 1 else 2
def pushFee (dest : Nat) := if dest = 0 then 2 else 3
def divideFee : Exact → Nat | .input => 5 | .output => 11
def divideBytes : Exact → Nat | .input => 1 | .output => 4
def divideOps : Exact → List Insn
  | .input => [.op 4]
  | .output => [.op 4,.lit 1 1,.op 1]

/-- The arithmetic leaves the memory untouched. The caller proves the
    revert and reply continuations for the concrete layout. -/
def check (c : Bytes) (pc reject reply : Nat) (e : Exact) : Bool :=
  let gate := pc+34
  let divide := gate+1+size reject+1
  decide (pc ∈ jumpdests c ∧ reject ∈ jumpdests c ∧ reply ∈ jumpdests c ∧ reject ≠ reply) &&
  sees c pc (ops e) &&
  sees c gate [.lit (size reject) reject,.op 0x57] &&
  sees c divide (divideOps e) &&
  sees c (divide+divideBytes e) [.lit (size reply) reply,.op 0x56]

def fee (reject reply : Nat) (e : Exact) : DSL.Result → Nat
  | .failure _ => 88 + (pushFee reject+10)
  | .success _ => 88 + (pushFee reject+10) + (divideFee e + (pushFee reply+8))

def landing (reject reply : Nat) (m : Bytes) (q : Operands) : DSL.Result → Frame
  | .failure _ => ⟨reject,[q.a,q.b],m⟩
  | .success v => ⟨reply,[v],m⟩

variable {c : Bytes} {i : Input} {m : Bytes} {pc dest reject reply : Nat} {e : Exact}

private theorem push {xs : List Nat}
    (op : (c[pc]?.getD 0).toNat = 95+size dest)
    (val : read (size dest) (c.drop (pc+1)) = dest) :
    step c i ⟨pc,xs,m⟩ = .next (pushFee dest) ⟨pc+1+size dest,dest::xs,m⟩ := by
  by_cases zero : dest = 0
  · subst dest
    simp only [step,op]
    rfl
  by_cases near : dest < 256
  · simp only [size,pushFee,zero,near,↓reduceIte] at *
    exact Proof.Steps.push1 op val
  · simp only [size,pushFee,zero,near,↓reduceIte] at *
    exact push2 op val

private theorem test (q : Operands)
    (h : sees c pc [.lit (size dest) dest,.op 0x57] = true)
    (valid : dest ∈ jumpdests c) :
    Path.Below 6 c i ⟨pc,[q.bad,q.a,q.b],m⟩ (pushFee dest+10)
      ⟨if q.bad = 0 then pc+1+size dest+1 else dest,[q.a,q.b],m⟩ := by
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨a,v⟩,b,_⟩ := h
  refine Path.Below.cons (push a v) (by simp [pushFee]; split <;> decide) ?_
  exact Path.Below.cons (Proof.Steps.conditional b valid) (by simp) (.refl _)

private theorem jump (x : Nat)
    (h : sees c pc [.lit (size dest) dest,.op 0x56] = true)
    (valid : dest ∈ jumpdests c) :
    Path.Below 6 c i ⟨pc,[x],m⟩ (pushFee dest+8) ⟨dest,[x],m⟩ := by
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨a,v⟩,b,_⟩ := h
  refine Path.Below.cons (push a v) (by simp [pushFee]; split <;> decide) ?_
  refine Path.Below.first (g := 8) ?_ (by simp) (.refl _)
  simp only [step,b,ite_eq_left valid]

private theorem divide (a b : Nat) (h : sees c pc (divideOps e) = true) :
    Path.Below 6 c i ⟨pc,[a,b],m⟩ (divideFee e) ⟨pc+divideBytes e,[result e a b],m⟩ := by
  cases e <;> simp only [divideOps,sees,Bool.and_eq_true,decide_eq_true_eq] at h
  · refine Path.Below.first (g := 5) ?_ (by simp [divideFee]) (.refl _)
    simp only [step,h.1]; rfl
  · obtain ⟨d,⟨a',v⟩,j,_⟩ := h
    refine Path.Below.first (g := 5) (b := ⟨pc+1,[a/b],m⟩) ?_ (by simp [divideFee]) ?_
    · simp only [step,d]
    refine Path.Below.first (Proof.Steps.push1 a' v) (by simp [divideFee]) ?_
    refine Path.Below.first (g := 3) ?_ (by simp [divideFee]) (.refl _)
    simp only [step,j]; rfl

/-- One relocatable bytecode theorem covers both price directions. The path
    includes the initial JUMPDEST and excludes the destination instruction. -/
theorem bounded (ok : check c pc reject reply e = true) (i : Input) (m : Bytes) (x y n : Nat)
    (wy : y < modulus) (pos : 0 < n ∨ e = .output ∧ 0 < x) :
    Path.Below 6 c i ⟨pc,[x,y,n],m⟩ (fee reject reply e (price e x y n))
      (landing reject reply m (evaluate e x y n) (price e x y n)) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨_,bad,good,_⟩,ops⟩,gate⟩,ratio⟩,exit⟩ := ok
  let q := evaluate e x y n
  have p := (boundedPrefix e i m x y n ops).trans (test q gate bad)
  rw [correctPeer e x y n wy pos]
  by_cases accepts : q.bad = 0
  · rw [ite_eq_left accepts] at p ⊢
    exact p.trans ((divide q.a q.b ratio).trans (jump _ exit good))
  · rw [ite_eq_right accepts] at p ⊢
    exact p

/-- The two routines each peak at six words, including their three arguments.
    The saved stack survives both the success and the rejection branch. -/
theorem runTail (ok : check c pc reject reply e = true) (i : Input) (m : Bytes)
    (tail : List Nat) (room : tail.length + 6 ≤ 1024) (x y n : Nat)
    (_wx : x < modulus) (wy : y < modulus) (_wn : n < modulus)
    (pos : 0 < n ∨ e = .output ∧ 0 < x) :
    Path c i ⟨pc,x::y::n::tail,m⟩ (fee reject reply e (price e x y n))
      ((landing reject reply m (evaluate e x y n) (price e x y n)).withTail tail) :=
  (bounded ok i m x y n wy pos).append tail room

theorem run (ok : check c pc reject reply e = true) (i : Input) (m : Bytes) (x y n : Nat)
    (_wx : x < modulus) (wy : y < modulus) (_wn : n < modulus) (pos : 0 < n) :
    Path c i ⟨pc,[x,y,n],m⟩ (fee reject reply e (price e x y n))
      (landing reject reply m (evaluate e x y n) (price e x y n)) :=
  (bounded ok i m x y n wy (.inl pos)).path (by decide)

end FormalEVM.Exchange.Price

import FormalEVM.Exchange.PriceBlocks

namespace FormalEVM.Exchange.Price
open EVM DSL.Exchange IR.Region
set_option maxHeartbeats 900000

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

variable {c : Bytes} {pc reject reply : Nat} {e : Exact}

/-- One relocatable bytecode theorem covers both price directions. The path
    includes the initial JUMPDEST and excludes the destination instruction. -/
theorem bounded (ok : check c pc reject reply e = true) (i : Input) (m : Bytes) (x y n : Nat)
    (wy : y < modulus) (pos : 0 < n ∨ e = .output ∧ 0 < x) :
    Path.Below 6 c i ⟨pc,[x,y,n],m⟩ (fee reject reply e (price e x y n))
      (landing reject reply m (evaluate e x y n) (price e x y n)) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨_,bad,good,_⟩,ops⟩,gate⟩,ratio⟩,exit⟩ := ok
  let q := evaluate e x y n
  have p := (boundedPrefix e i m x y n ops).trans (Tail.test q gate bad)
  rw [correctPeer e x y n wy pos]
  by_cases accepts : q.bad = 0
  · rw [ite_eq_left accepts] at p ⊢
    exact p.trans ((Tail.divide q.a q.b ratio).trans (Tail.jump _ exit good))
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

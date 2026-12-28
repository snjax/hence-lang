import Hence.World.Fuel
import Hence.World.ExecutionOps

/-! Symbolic words of the Core checker. A term denotes a natural number under
a valuation, which fixes the entered frame, its journal and every value that
the code cannot predict, such as a reply or a gas reading. -/
namespace Hence.Core.Exec
open EVM World

abbrev Journal := World.Execution.State

inductive Un where
  | not | iszero
  deriving DecidableEq, Repr, Hashable

inductive Bin where
  | add | mul | sub | div | mod | lt | gt | slt | sgt | eq | and | or | xor | byte | shl | shr
  deriving DecidableEq, Repr, Hashable

/-- Byte strings that the frame can only read: calldata, the running code
(which includes constructor arguments) and the reply of a numbered call. -/
inductive Buf where
  | data | code | reply (call : Nat)
  deriving DecidableEq, Repr, Hashable

/-- `nil` and `cons` only occur within `hash`, where they list the words of the
preimage. Keeping them here leaves one plain inductive type. -/
inductive W where
  | lit (n : Nat)
  | var (i : Nat)
  | caller | self | value | time
  /-- The ether of the owner. Every call and creation begins a new epoch, so an
  old value says nothing about it later. -/
  | bal (epoch : Nat)
  /-- The length of the code of any account. -/
  | codeSize (epoch : Nat) (a : W)
  | size (b : Buf)
  | word (b : Buf) (off : Nat)
  /-- 32 bytes at a place that the input itself names. -/
  | fetch (b : Buf) (at_ : W)
  | un (op : Un) (a : W)
  | bin (op : Bin) (a b : W)
  | addmod (a b m : W)
  | mulmod (a b m : W)
  | ite (c a b : W)
  /-- Persistent and transient storage of the owner, before any write that
  the symbolic state still lists. The epoch counts external calls. -/
  | sel (epoch : Nat) (key : W)
  | tsel (epoch : Nat) (key : W)
  | hash (args : W)
  | nil
  | cons (head tail : W)
  deriving DecidableEq, Repr, Hashable, Inhabited

/-- One counter numbers variables, replies and epochs. `world 0` is the journal
of the entered frame and `world i` the journal when call `i` returned. `asked`
lists every preimage hashed during the whole history under consideration. -/
structure Val where
  frame : World.Frame
  asked : List EVM.Bytes
  world : Nat → Journal
  var : Nat → Nat
  reply : Nat → EVM.Bytes
  /-- The tables of the specification when call `i` returned. They matter only if
  the call left methods open. -/
  state : Nat → String → List Nat → Nat := fun _ _ _ => 0
  /-- What was in the storage before the contract. It matters only where the contract has no cell. -/
  left : Nat → Nat := fun _ => 0

abbrev Val.base (ρ : Val) : Journal := ρ.world 0

def Val.store (ρ : Val) (e : Nat) : Nat → Nat :=
  (ρ.world e).ledger.state.current ρ.frame.owner

def Val.tstore (ρ : Val) (e : Nat) : Nat → Nat :=
  (ρ.world e).ledger.state.transient ρ.frame.owner

def Val.balance (ρ : Val) (e : Nat) : Nat := (ρ.world e).ledger.balance ρ.frame.owner

/-- The length of the code of an account. All codes are shorter than a machine word can tell, see `Sound.Sized`. -/
def Val.codeSize (ρ : Val) (e a : Nat) : Nat := ((ρ.world e).ledger.code (Fin.ofNat _ a)).length % modulus

def Val.buf (ρ : Val) : Buf → EVM.Bytes
  | .data => ρ.frame.data
  | .code => ρ.base.ledger.code ρ.frame.codeAt
  | .reply i => ρ.reply i

def Un.eval : Un → Nat → Nat
  | .not, x => modulus-1-x
  | .iszero, x => flag (x = 0)

def Bin.eval : Bin → Nat → Nat → Nat
  | .add, x, y => (x+y)%modulus
  | .mul, x, y => (x*y)%modulus
  | .sub, x, y => (x+modulus-y)%modulus
  | .div, x, y => x/y
  | .mod, x, y => if y = 0 then 0 else x%y
  | .lt, x, y => flag (x < y)
  | .gt, x, y => flag (x > y)
  | .slt, x, y => flag (signedWord x < signedWord y)
  | .sgt, x, y => flag (signedWord x > signedWord y)
  | .eq, x, y => flag (x = y)
  | .and, x, y => x &&& y
  | .or, x, y => x ||| y
  | .xor, x, y => x ^^^ y
  | .byte, x, y => byteAt x y
  | .shl, x, y => if x < 256 then (y <<< x)%modulus else 0
  | .shr, x, y => y >>> x

variable [H : Hash]

mutual
def W.den (ρ : Val) : W → Nat
  | .lit n => n % modulus
  | .var i => ρ.var i
  | .caller => ρ.frame.sender.val
  | .self => ρ.frame.owner.val
  | .value => ρ.frame.value
  | .time => ρ.base.ledger.state.timestamp.val
  | .bal e => ρ.balance e
  | .codeSize e a => ρ.codeSize e (a.den ρ)
  | .size b => (ρ.buf b).length
  | .word b off => read 32 ((ρ.buf b).drop off)
  | .fetch b k => read 32 ((ρ.buf b).drop (k.den ρ))
  | .un op a => op.eval (a.den ρ)
  | .bin op a b => op.eval (a.den ρ) (b.den ρ)
  | .addmod a b m => if m.den ρ = 0 then 0 else (a.den ρ + b.den ρ) % m.den ρ
  | .mulmod a b m => if m.den ρ = 0 then 0 else (a.den ρ * b.den ρ) % m.den ρ
  | .ite c a b => if c.den ρ = 0 then b.den ρ else a.den ρ
  | .sel e k => ρ.store e (k.den ρ)
  | .tsel e k => ρ.tstore e (k.den ρ)
  | .hash args => H.word (args.bytes ρ)
  | .nil | .cons .. => 0
def W.bytes (ρ : Val) : W → EVM.Bytes
  | .cons a rest => write 32 (a.den ρ) ++ rest.bytes ρ
  | _ => []
end

/-- Physical side conditions of an entered frame. None restricts a request:
every word of the machine is below 2^256, and a call pays before it enters. -/
structure Val.WF (ρ : Val) : Prop where
  gas : ρ.frame.gas < 2^64
  value : ρ.frame.value < modulus
  funds : ρ.frame.value ≤ ρ.base.ledger.balance ρ.frame.owner
  size : ∀ b, (ρ.buf b).length < modulus
  /-- A caller pays for the memory that the calldata comes from. -/
  short : ρ.frame.data.length < 2^64
  /-- A callee pays for the memory that it returns. -/
  heard : ∀ i, (ρ.reply i).length < 2^64
  var : ∀ i, ρ.var i < modulus
  store : ∀ e k, k < modulus → ρ.store e k < modulus
  tstore : ∀ e k, k < modulus → ρ.tstore e k < modulus
  /-- Less than `2^256` wei exist. -/
  rich : ∀ e, ρ.balance e < modulus

omit H in
/-- The balance at entry has the payment in it. A later balance need not have it. -/
theorem Val.WF.paid {ρ : Val} (h : ρ.WF) : ρ.frame.value ≤ ρ.balance 0 := h.funds

omit H in
theorem flag_lt (p : Prop) [Decidable p] : flag p < modulus := by
  unfold flag; split <;> decide

omit H in
theorem byteAt_lt (x y : Nat) : byteAt x y < modulus := by
  unfold byteAt
  split
  · exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  · decide

omit H in
theorem Un.eval_lt (op : Un) (x : Nat) : op.eval x < modulus := by
  cases op
  · change 2^256-1-x < 2^256; omega
  · exact flag_lt _

omit H in
theorem Bin.eval_lt (op : Bin) {x y : Nat} (hx : x < modulus) (hy : y < modulus) :
    op.eval x y < modulus := by
  cases op <;> simp only [eval]
  case add | mul | sub => exact Nat.mod_lt _ (by decide)
  case div => exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
  case mod =>
    split
    · decide
    · exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx
  case lt | gt | slt | sgt | eq => exact flag_lt _
  case and => exact Nat.and_lt_two_pow _ hy
  case or => exact Nat.or_lt_two_pow hx hy
  case xor => exact Nat.xor_lt_two_pow hx hy
  case byte => exact byteAt_lt _ _
  case shl =>
    split
    · exact Nat.mod_lt _ (by decide)
    · decide
  case shr => exact Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hy

theorem W.den_lt {ρ : Val} (h : ρ.WF) (t : W) : t.den ρ < modulus := by
  induction t with
  | lit => rw [den]; exact Nat.mod_lt _ (by decide)
  | var => rw [den]; exact h.var _
  | caller => rw [den]; exact Nat.lt_trans ρ.frame.sender.isLt (by decide)
  | self => rw [den]; exact Nat.lt_trans ρ.frame.owner.isLt (by decide)
  | value => rw [den]; exact h.value
  | time => rw [den]; exact ρ.base.ledger.state.timestamp.isLt
  | bal => rw [den]; exact h.rich _
  | codeSize => rw [den]; exact Nat.mod_lt _ (by decide)
  | size => rw [den]; exact h.size _
  | word | fetch => rw [den]; exact read_lt 32 _
  | un => rw [den]; exact Un.eval_lt _ _
  | bin _ _ _ ha hb => rw [den]; exact Bin.eval_lt _ ha hb
  | addmod a b m _ _ hm | mulmod a b m _ _ hm =>
    rw [den]
    split
    · decide
    · next nz => exact Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero nz)) hm
  | ite _ _ _ _ ha hb => rw [den]; split <;> assumption
  | sel _ _ hk => rw [den]; exact h.store _ _ hk
  | tsel _ _ hk => rw [den]; exact h.tstore _ _ hk
  | hash => rw [den]; exact H.lt _
  | nil | cons => rw [den]; decide

/-! ### Smart constructors

Folding literals keeps jump targets and memory offsets concrete. -/

def W.mkUn (op : Un) : W → W
  | .lit n => .lit (op.eval (n % modulus))
  | a => .un op a

/-- A mask that is at least as wide as what a shift leaves of a word. -/
def covers (m n : Nat) : Bool := let k := (m % modulus).log2+1; m % modulus = 2^k-1 && 256 ≤ n % modulus+k

/-- A counter that goes down by constants stays one difference, however often the loop ran. The upper part of a word of the
input has one form, whether the code shifts or divides, and whether it masks what is left or not. -/
def W.mkBin (op : Bin) (a b : W) : W :=
  match op, a, b with
  | op, .lit x, .lit y => .lit (op.eval (x % modulus) (y % modulus))
  | .sub, .bin .sub a (.lit x), .lit y => .bin .sub a (.lit ((x+y) % modulus))
  | .div, .word b off, .lit y =>
    if y % modulus = 2^(y % modulus).log2 then .bin .shr (.lit (y % modulus).log2) (.word b off) else .bin .div (.word b off) (.lit y)
  | .and, .lit m, .bin .shr (.lit n) (.word b off) =>
    if covers m n then .bin .shr (.lit n) (.word b off) else .bin .and (.lit m) (.bin .shr (.lit n) (.word b off))
  | .and, .bin .shr (.lit n) (.word b off), .lit m =>
    if covers m n then .bin .shr (.lit n) (.word b off) else .bin .and (.bin .shr (.lit n) (.word b off)) (.lit m)
  | op, a, b => .bin op a b

def W.mkIte (c a b : W) : W :=
  if a = b then a else .ite c a b

theorem W.mkUn_den (ρ : Val) (op : Un) (a : W) :
    (mkUn op a).den ρ = op.eval (a.den ρ) := by
  unfold mkUn
  split
  · rw [den,den,Nat.mod_eq_of_lt (Un.eval_lt _ _)]
  · rw [den]

omit H in
theorem covers_and {m n x : Nat} (h : covers m n = true) (small : x < modulus) : x >>> (n % modulus) &&& (m % modulus) = x >>> (n % modulus) := by
  simp only [covers,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [h.1,Nat.and_two_pow_sub_one_eq_mod]
  refine Nat.mod_eq_of_lt ?_
  rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← Nat.pow_add]
  exact Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by omega))

theorem W.mkBin_den (ρ : Val) (op : Bin) (a b : W) :
    (mkBin op a b).den ρ = op.eval (a.den ρ) (b.den ρ) := by
  unfold mkBin
  split
  · rw [den,den,den,Nat.mod_eq_of_lt (Bin.eval_lt _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)))]
  · next a x y =>
    simp only [den,Bin.eval]
    generalize a.den ρ = n
    unfold modulus
    omega
  · next b off y =>
    split
    · next h =>
      have small : (y % modulus).log2 < modulus := Nat.lt_of_le_of_lt (Nat.log2_le_self _) (Nat.mod_lt _ (by decide))
      simp only [den,Bin.eval]
      rw [Nat.mod_eq_of_lt small,Nat.shiftRight_eq_div_pow,← h]
    · simp only [den]
  · next m n b off =>
    split
    · next h => simp only [den,Bin.eval]; rw [Nat.and_comm,covers_and h (read_lt 32 _)]
    · simp only [den]
  · next n b off m =>
    split
    · next h => simp only [den,Bin.eval]; rw [covers_and h (read_lt 32 _)]
    · simp only [den]
  · rw [den]

theorem W.mkIte_den (ρ : Val) (c a b : W) :
    (mkIte c a b).den ρ = if c.den ρ = 0 then b.den ρ else a.den ρ := by
  unfold mkIte
  split
  · next h => subst h; split <;> rfl
  · rw [den]

/-! ### Scope

An extended valuation may only choose values the state does not mention yet.
The executor checks this at each new name instead of relying on an invariant. -/

def Buf.within (n : Nat) : Buf → Bool
  | .reply i => i < n
  | _ => true

def W.within (n : Nat) : W → Bool
  | .var i | .bal i => i < n
  | .size b | .word b _ => b.within n
  | .fetch b a => b.within n && a.within n
  | .un _ a => a.within n
  | .bin _ a b => a.within n && b.within n
  | .addmod a b m => a.within n && b.within n && m.within n
  | .mulmod a b m => a.within n && b.within n && m.within n
  | .ite c a b => c.within n && a.within n && b.within n
  | .sel e k | .tsel e k | .codeSize e k => e < n && k.within n
  | .hash a => a.within n
  | .cons a b => a.within n && b.within n
  | _ => true

theorem Buf.within_more {b : Buf} {m n : Nat} (h : b.within m = true) (le : m ≤ n) : b.within n = true := by
  cases b <;> simp only [within,decide_eq_true_eq] at h ⊢ <;> omega

theorem W.within_more {w : W} {m n : Nat} (h : w.within m = true) (le : m ≤ n) : w.within n = true := by
  induction w <;> simp_all only [within,Bool.and_eq_true,decide_eq_true_eq,and_self,and_true] <;>
    first | omega | exact Buf.within_more h le | exact Buf.within_more h.1 le

structure Agree (n : Nat) (ρ σ : Val) : Prop where
  pos : 0 < n
  frame : σ.frame = ρ.frame
  asked : σ.asked = ρ.asked
  world : ∀ i, i < n → σ.world i = ρ.world i
  var : ∀ i, i < n → σ.var i = ρ.var i
  reply : ∀ i, i < n → σ.reply i = ρ.reply i
  state : ∀ i, i < n → σ.state i = ρ.state i
  left : σ.left = ρ.left

omit H in
theorem Agree.refl {n : Nat} (pos : 0 < n) (ρ : Val) : Agree n ρ ρ :=
  ⟨pos,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩

omit H in
theorem Agree.trans {n m : Nat} {ρ σ τ : Val} (h : Agree n ρ σ) (k : Agree m σ τ)
    (le : n ≤ m) : Agree n ρ τ :=
  ⟨h.pos,k.frame.trans h.frame,k.asked.trans h.asked,
   fun i lt => (k.world i (Nat.lt_of_lt_of_le lt le)).trans (h.world i lt),
   fun i lt => (k.var i (Nat.lt_of_lt_of_le lt le)).trans (h.var i lt),
   fun i lt => (k.reply i (Nat.lt_of_lt_of_le lt le)).trans (h.reply i lt),
   fun i lt => (k.state i (Nat.lt_of_lt_of_le lt le)).trans (h.state i lt),k.left.trans h.left⟩

omit H in
theorem Agree.base {n : Nat} {ρ σ : Val} (h : Agree n ρ σ) : σ.base = ρ.base := h.world 0 h.pos

omit H in
theorem Agree.buf {n : Nat} {ρ σ : Val} (h : Agree n ρ σ) {b : Buf} (ok : b.within n = true) :
    σ.buf b = ρ.buf b := by
  cases b with
  | data => simp only [Val.buf,h.frame]
  | code => simp only [Val.buf,h.frame,h.base]
  | reply i => exact h.reply i (of_decide_eq_true ok)

theorem Agree.both {n : Nat} {ρ σ : Val} (h : Agree n ρ σ) (t : W) (ok : t.within n = true) :
    t.den σ = t.den ρ ∧ t.bytes σ = t.bytes ρ := by
  induction t with
  | lit | nil => exact ⟨rfl,rfl⟩
  | var i => exact ⟨h.var i (of_decide_eq_true ok),rfl⟩
  | caller | self | value => simp only [W.den,W.bytes,h.frame,and_self]
  | time => simp only [W.den,W.bytes,h.base,and_self]
  | bal e => simp only [W.den,W.bytes,Val.balance,h.world e (of_decide_eq_true ok),h.frame,and_self]
  | size | word => simp only [W.den,W.bytes,h.buf ok,and_self]
  | fetch _ _ ih =>
    simp only [W.within,Bool.and_eq_true] at ok
    simp only [W.den,W.bytes,h.buf ok.1,(ih ok.2).1,and_self]
  | un _ _ ih => simp only [W.den,W.bytes,(ih ok).1,and_self]
  | bin _ _ _ ha hb =>
    simp only [W.within,Bool.and_eq_true] at ok
    simp only [W.den,W.bytes,(ha ok.1).1,(hb ok.2).1,and_self]
  | addmod _ _ _ ha hb hm | mulmod _ _ _ ha hb hm | ite _ _ _ ha hb hm =>
    simp only [W.within,Bool.and_eq_true] at ok
    simp only [W.den,W.bytes,(ha ok.1.1).1,(hb ok.1.2).1,(hm ok.2).1,and_self]
  | sel e _ ih | tsel e _ ih | codeSize e _ ih =>
    simp only [W.within,Bool.and_eq_true,decide_eq_true_eq] at ok
    simp only [W.den,W.bytes,Val.store,Val.tstore,Val.codeSize,h.world e ok.1,h.frame,(ih ok.2).1,and_self]
  | hash _ ih => simp only [W.den,W.bytes,(ih ok).2,and_self]
  | cons _ _ ha hb =>
    simp only [W.within,Bool.and_eq_true] at ok
    simp only [W.den,W.bytes,(ha ok.1).1,(hb ok.2).2,and_self]

theorem Agree.bytes {n : Nat} {ρ σ : Val} (h : Agree n ρ σ) {t : W} (ok : t.within n = true) :
    t.bytes σ = t.bytes ρ := (h.both t ok).2

theorem Agree.den {n : Nat} {ρ σ : Val} (h : Agree n ρ σ) {t : W} (ok : t.within n = true) :
    t.den σ = t.den ρ := (h.both t ok).1

end Hence.Core.Exec

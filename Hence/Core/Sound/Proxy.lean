import Hence.Core.Sound.Relay
import Hence.Core.Exec.Space
import Hence.Core.Exec.Sound

/-! Code that passes every call on.

A proxy has code of its own, but no behavior of its own: it gives the whole calldata to other code with DELEGATECALL
and returns the answer unchanged. The compilers of others write such code in many ways, so nothing here depends on its
shape. `Front.checks` follows the bytes from the first instruction on every way to the call, and from there to the end.
On the stack it knows literals, the length of the calldata, and words that come from the storage.

A test of something it does not know, for example of the first four bytes of the calldata, splits the way in two. Both
have to pass the call on to the same place. -/
namespace Hence.Core.Sound
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution Storage

/-- What is known about a word on the stack. -/
inductive Known where
  | lit (n : Nat)
  /-- How many bytes are passed on: the calldata before the call and the answer behind it. -/
  | size
  | word (slot : Nat)
  /-- The address in a word of the storage. -/
  | low (slot : Nat)
  /-- At least the gas that is left. -/
  | gas
  | any
  deriving DecidableEq, Repr, Inhabited

/-- What the frame passes on, and what its storage has. -/
structure Load where
  bytes : Bytes
  word : Nat → Nat

def Known.Is (e : Load) (g : Nat) : Known → Nat → Prop
  | .lit n, x => x = n
  | .size, x => x = e.bytes.length
  | .word k, x => x = e.word k
  | .low k, x => x = e.word k % 2^160
  | .gas, x => g ≤ x
  | .any, _ => True

def Known.All (e : Load) (g : Nat) : List Known → List Nat → Prop
  | [], [] => True
  | t::ts, x::xs => t.Is e g x ∧ All e g ts xs
  | _, _ => False

/-- What is known at one instruction. `cells` are words of the memory at literal places, and `copy` is the place of
the bytes that are passed on. -/
structure Look where
  pc : Nat
  st : List Known := []
  cells : List (Nat × Nat) := []
  copy : Option Nat := none
  fee : Fee := {}
  deriving Repr, Inhabited

def Look.cell (l : Look) (a : Nat) : Known :=
  (l.cells.find? (·.1 = a)).elim .any fun c => .lit (c.2 % modulus)

def Known.lit? : Known → Option Nat
  | .lit n => some n
  | _ => none

def Known.map (f : Nat → Nat) (v : Known) : Known := v.lit?.elim .any fun n => .lit (f n)

/-- What is known about the result of an instruction with two operands. -/
def Known.mix (b : Exec.Bin) (x y : Known) : Known :=
  match b, x, y with
  | b, .lit m, .lit n => .lit (b.eval m n)
  | .and, .lit m, .word k | .and, .word k, .lit m | .and, .lit m, .low k | .and, .low k, .lit m =>
    if m = 2^160-1 then .low k else .any
  -- Without the optimiser solc cuts a value out of its word even if it stands at the right end.
  | .div, x, .lit 1 => x
  | .shr, .lit 0, x => x
  | _, _, _ => .any

/-- The ways behind one instruction. `tail` says that the call is over. -/
def Look.next (R : Bytes) (dests : List Nat) (tail : Bool) (l : Look) : Option (List Look) :=
  let op := (R[l.pc]?.getD 0).toNat
  let go (c : Nat) (st : List Known) : Option (List Look) := some [{l with pc := l.pc+1, st, fee := l.fee.add c}]
  let copied (dst : Nat) (st : List Known) : Option (List Look) := some [{
    pc := l.pc+1, st, fee := l.fee.copy dst, copy := some dst, cells := l.cells.filter fun c => decide (c.1 + 32 ≤ dst)}]
  if 1000 < l.st.length then none else
  match op, l.st with
  | 0x50, _::s => go 2 s
  | 0x51, .lit a::s => go (3 + EVM.memCost (a+32)) ((l.cell a)::s)
  | 0x52, .lit a::v::s => some [{
      pc := l.pc+1, st := s, fee := l.fee.add (3 + EVM.memCost (a+32))
      cells := (v.lit?.map (a,·)).toList ++ l.cells.filter fun c => decide (c.1 + 32 ≤ a ∨ a + 32 ≤ c.1)
      copy := l.copy.filter fun o => decide (a + 32 ≤ o)}]
  | 0x54, k::s => if tail then none else go 2100 (k.lit?.elim .any .word::s)
  | 0x56, .lit d::s => if dests.contains d then some [{l with pc := d, st := s, fee := l.fee.add 8}] else none
  | 0x57, .lit d::c::s =>
    let stay := {l with pc := l.pc+1, st := s, fee := l.fee.add 10}
    let jump := {l with pc := d, st := s, fee := l.fee.add 10}
    if c = .lit 0 then some [stay] else if dests.contains d then
      some (if c.lit?.isSome then [jump] else [stay,jump]) else none
  | 0x15, x::s => go 3 (x.map (EVM.flag <| · = 0)::s)
  | 0x19, x::s => go 3 (x.map (modulus-1-·)::s)
  | 0x0a, .lit x::.lit y::s => go (10+50*EVM.byteLength y) (.lit (EVM.power x y)::s)
  | 0x5b, s => go 1 s
  | 0x5f, s => go 2 (.lit 0::s)
  | 0x5a, s => go 2 (.gas::s)
  | 0x34, s | 0x38, s => go 2 (.any::s)
  | 0x35, _::s => go 3 (.any::s)
  | 0x33, s => go 2 (.any::s)
  | 0x36, s => go 2 ((if tail then .any else .size)::s)
  | 0x3d, s => go 2 ((if tail then .size else .lit 0)::s)
  | 0x37, .lit d::.lit 0::.size::s => if tail then none else copied d s
  | 0x3e, .lit d::.lit 0::.size::s => if tail then copied d s else none
  | op, s =>
    if 0x60 ≤ op ∧ op ≤ 0x7f then
      some [{l with pc := l.pc+1+(op-0x5f), st := .lit (EVM.read (op-0x5f) (R.drop (l.pc+1)))::s, fee := l.fee.add 3}]
    else if 0x80 ≤ op ∧ op ≤ 0x8f then s[op-0x80]?.bind fun x => go 3 (x::s)
    else if 0x90 ≤ op ∧ op ≤ 0x9f then
      match s with
      | x::r => (x::r)[op-0x8f]?.bind fun y => go 3 (((x::r).set 0 y).set (op-0x8f) x)
      | [] => none
    else match Exec.binOp op, s with
      | some (b,c), x::y::s => go c (Known.mix b x y::s)
      | _, _ => none

/-- Every way comes to a place that `stop` accepts. -/
def walks (R : Bytes) (dests : List Nat) (tail : Bool) (stop : Look → Bool) : Nat → Look → Bool
  | 0, _ => false
  | n+1, l => stop l || match l.next R dests tail with
    | none => false
    | some ls => ls.all (walks R dests tail stop n)

/-- Where the address of the other code comes from. -/
inductive Site where
  | code (a : Nat)
  | slot (k : Nat)
  deriving DecidableEq, Repr, Inhabited

def Site.at (word : Nat → Nat) : Site → Address
  | .code a => Fin.ofNat _ a
  | .slot k => Fin.ofNat _ (word k)

def Known.site : Known → Option Site
  | .lit a => some (.code a)
  | .word k | .low k => some (.slot k)
  | _ => none

/-- What stays true while the other code runs. -/
def Known.keep : Known → Known
  | .lit n => .lit n
  | _ => .any

/-- Code that passes every call on to `site`. The prices are those of its own instructions, for calldata and for an
answer of `n` bytes. -/
structure Front extends Toll where
  site : Site
  deriving DecidableEq, Repr, Inhabited

/-- The answer is the answer of the other code. -/
def Front.ends (F : Front) (R : Bytes) (ok : Bool) (l : Look) : Bool :=
  (R[l.pc]?.getD 0) == (if ok then 0xf3 else 0xfd) && match l.st with
    | .lit o::.size::_ => l.copy == some o && l.fee.le F.after
    | _ => false

def Front.steps : Nat := 1000

/-- The call has all calldata and all gas, and both ends behind it are right. -/
def Front.hands (F : Front) (R : Bytes) (dests : List Nat) (l : Look) : Bool :=
  (R[l.pc]?.getD 0) == 0xf4 && match l.st with
    | .gas::a::.lit o::.size::_::.lit 0::s =>
      a.site == some F.site && l.copy == some o && l.fee.le F.before &&
        [true,false].all fun ok => walks R dests true (F.ends R ok) steps
          {pc := l.pc+1, st := .lit (if ok then 1 else 0)::s.map Known.keep}
    | _ => false

/-- Computed from the bytes alone. -/
def Front.checks (F : Front) (R : Bytes) : Bool :=
  let dests := EVM.jumpdests R
  walks R dests false (F.hands R dests) steps {pc := 0}

/-- Every place where a way ends that `stop` accepts. Only for the search. -/
def arrivals (R : Bytes) (dests : List Nat) (tail : Bool) (stop : Look → Bool) : Nat → Look → Option (List Look)
  | 0, _ => none
  | n+1, l => if stop l then some [l] else do
    let ls ← l.next R dests tail
    let all ← ls.mapM (arrivals R dests tail stop n)
    pure all.flatten

/-- The site and the prices of a code that passes its calls on. Nothing depends on this search, `checks` looks at what
it finds. -/
def Front.find (R : Bytes) : Option Front := do
  let dests := EVM.jumpdests R
  let is (b : UInt8) (l : Look) := R[l.pc]?.getD 0 == b
  let calls ← arrivals R dests false (is 0xf4) steps {pc := 0}
  let first ← calls.head?
  let site ← (← first.st[1]?).site
  let tails ← calls.mapM fun l => [true,false].mapM fun ok => arrivals R dests true (is (if ok then 0xf3 else 0xfd)) steps
    {pc := l.pc+1, st := .lit (if ok then 1 else 0)::(l.st.drop 6).map Known.keep}
  let F : Front := {site, before := (calls.map (·.fee)).foldl Fee.join {}, after := (tails.flatten.flatten.map (·.fee)).foldl Fee.join {}}
  if F.checks R then some F else none

/-! ### What the steps do -/

variable {e : Load} {g g' n : Nat} {l l' : Look} {R : Bytes}

theorem Known.Is.less {t : Known} {x : Nat} (h : t.Is e g x) (le : g' ≤ g) : t.Is e g' x := by
  cases t <;> first | exact h | exact Nat.le_trans le h

theorem Known.All.less {ts : List Known} {xs : List Nat} (h : Known.All e g ts xs) (le : g' ≤ g) : Known.All e g' ts xs := by
  induction ts generalizing xs with
  | nil => cases xs with | nil => trivial | cons => exact h.elim
  | cons t ts ih => cases xs with
    | nil => exact h
    | cons x xs => exact ⟨h.1.less le,ih h.2⟩

theorem Known.All.length {ts : List Known} {xs : List Nat} (h : Known.All e g ts xs) : xs.length = ts.length := by
  induction ts generalizing xs with
  | nil => cases xs with | nil => rfl | cons => exact h.elim
  | cons t ts ih => cases xs with | nil => exact h.elim | cons x xs => exact congrArg (·+1) (ih h.2)

theorem Known.All.get {ts : List Known} {xs : List Nat} (h : Known.All e g ts xs) {i : Nat} {t : Known} (at_ : ts[i]? = some t) :
    ∃ x, xs[i]? = some x ∧ t.Is e g x := by
  induction ts generalizing xs i with
  | nil => simp at at_
  | cons s ts ih => cases xs with
    | nil => exact h.elim
    | cons x xs => cases i with
      | zero => cases at_; exact ⟨x,rfl,h.1⟩
      | succ i => exact ih h.2 at_

theorem Known.All.set {ts : List Known} {xs : List Nat} (h : Known.All e g ts xs) {t : Known} {x : Nat} (is : t.Is e g x) (i : Nat) :
    Known.All e g (ts.set i t) (xs.set i x) := by
  induction ts generalizing xs i with
  | nil => cases xs with | nil => exact h | cons => exact h.elim
  | cons s ts ih => cases xs with
    | nil => exact h.elim
    | cons y xs => cases i with
      | zero => exact ⟨is,h.2⟩
      | succ i => exact ⟨h.1,ih h.2 i⟩

theorem Known.All.split {ts : List Known} {xs : List Nat} (h : Known.All e g ts xs) (n : Nat) :
    Known.All e g (ts.take n) (xs.take n) ∧ Known.All e g (ts.drop n) (xs.drop n) := by
  induction ts generalizing xs n with
  | nil => cases xs with | nil => cases n <;> exact ⟨trivial,trivial⟩ | cons => exact h.elim
  | cons s ts ih => cases xs with
    | nil => exact h.elim
    | cons y xs => cases n with
      | zero => exact ⟨trivial,h⟩
      | succ n => exact ⟨⟨h.1,(ih h.2 n).1⟩,(ih h.2 n).2⟩

theorem Known.All.keep {e' : Load} {ts : List Known} {xs : List Nat} (h : Known.All e g ts xs) : Known.All e' g' (ts.map Known.keep) xs := by
  induction ts generalizing xs with
  | nil => cases xs with | nil => trivial | cons => exact h.elim
  | cons s ts ih => cases xs with
    | nil => exact h.elim
    | cons y xs => exact ⟨by cases s <;> first | exact h.1 | trivial,ih h.2⟩

theorem Known.All.lits {ts : List Known} {xs ns : List Nat} (h : Known.All e g ts xs) (all : ts.mapM Known.lit? = some ns) : xs = ns := by
  induction ts generalizing xs ns with
  | nil => cases xs with | nil => cases all; rfl | cons => exact h.elim
  | cons s ts ih => cases xs with
    | nil => exact h.elim
    | cons y xs =>
      cases s with
      | lit n =>
        simp only [List.mapM_cons,Known.lit?,Option.bind_eq_bind,Option.bind_some] at all
        cases rest : ts.mapM Known.lit? with
        | none => rw [rest] at all; cases all
        | some ms => rw [rest] at all; cases all; rw [ih h.2 rest,show y = n from h.1]
      | _ => simp [List.mapM_cons,Known.lit?] at all

/-- The machine is where `l` says. -/
structure Look.Is (l : Look) (e : Load) (g : Nat) (cpu : EVM.Frame) : Prop where
  pc : cpu.pc = l.pc
  st : Known.All e g l.st cpu.stack
  cells : ∀ c ∈ l.cells, Exec.BytesAt cpu.memory c.1 (EVM.write 32 c.2)
  copy : ∀ o, l.copy = some o → Exec.BytesAt cpu.memory o e.bytes

theorem Known.map_is {v : Known} {x : Nat} (h : v.Is e g x) (f : Nat → Nat) : (v.map f).Is e g (f x) := by
  cases v <;> first | trivial | exact congrArg f h

theorem Known.mix_is {v w : Known} {x y : Nat} (h : v.Is e g x) (h' : w.Is e g y) (b : Exec.Bin) :
    (Known.mix b v w).Is e g (b.eval x y) := by
  have low (n : Nat) : n &&& (2^160-1) = n % 2^160 := Nat.and_two_pow_sub_one_eq_mod _ 160
  unfold Known.mix
  split
  · cases h; cases h'; rfl
  · split
    · next c => cases h; cases h'; subst c; exact (Nat.and_comm _ _).trans (low _)
    · trivial
  · split
    · next c => cases h; cases h'; subst c; exact low _
    · trivial
  · split
    · next c => cases h; cases h'; subst c; exact ((Nat.and_comm _ _).trans (low _)).trans (Nat.mod_mod _ _)
    · trivial
  · split
    · next c => cases h; cases h'; subst c; exact (low _).trans (Nat.mod_mod _ _)
    · trivial
  · cases h'; change Known.Is e g v (x/1); rw [Nat.div_one]; exact h
  · cases h; exact h'
  · trivial

variable [H : Hash] {p : Process} {j : State} {cpu : EVM.Frame} {tail : Bool}

/-- What the frame knows about itself. -/
structure Load.Of (e : Load) (tail : Bool) (p : Process) (j : State) : Prop where
  bytes : e.bytes = if tail then p.returnData else p.env.data
  word : tail = false → e.word = j.ledger.state.current p.env.owner
  before : tail = false → p.returnData = []

/-- One way goes on from here. -/
def Follows (e : Load) (tail : Bool) (p : Process) (j : State) (g : Nat) (cpu : EVM.Frame) (l l' : Look) : Prop :=
  ∃ c g' cpu' k, Goes c (put p g cpu j) (put p g' cpu' k) ∧ l.fee.den e.bytes.length + c ≤ l'.fee.den e.bytes.length ∧
    g' ≤ g ∧ l'.Is e g' cpu' ∧ Same j k ∧ (tail = true → k = j)

omit H in
theorem Look.Is.less (is : l.Is e g cpu) (le : g' ≤ g) : l.Is e g' cpu := ⟨is.pc,is.st.less le,is.cells,is.copy⟩

omit H in
theorem step_mload {R m : Bytes} {i : EVM.Input} {pc a : Nat} {st : List Nat} (op : (R[pc]?.getD 0).toNat = 0x51) :
    EVM.step R i ⟨pc,a::st,m⟩ = .next (3+EVM.expand m a 32)
      ⟨pc+1,EVM.read 32 (m.drop a)::st,EVM.Storage.extend m a 32⟩ := by
  rw [← Exec.put_same m a 32 (by decide)]
  unfold EVM.step; dsimp only; rw [op]; rfl

omit H in
theorem step_mstore {R m : Bytes} {i : EVM.Input} {pc a x : Nat} {st : List Nat} (op : (R[pc]?.getD 0).toNat = 0x52) :
    EVM.step R i ⟨pc,a::x::st,m⟩ = .next (3+EVM.expand m a 32) ⟨pc+1,st,EVM.put m a (EVM.write 32 x)⟩ := by
  unfold EVM.step; dsimp only; rw [op]; rfl

omit H in
theorem extended {m xs : Bytes} {k a n : Nat} (h : Exec.BytesAt m k xs) (pos : n ≠ 0) :
    Exec.BytesAt (EVM.Storage.extend m a n) k xs := by
  rw [Exec.extend_eq pos]; exact h.append _

omit H in
/-- What a word of the memory reads as. -/
theorem cell_read {m : Bytes} {a v : Nat} (h : Exec.BytesAt m a (EVM.write 32 v)) : EVM.read 32 (m.drop a) = v % modulus := by
  have part := h.part (o := 0) (n := 32) (.inl (by rw [EVM.write_length]; decide))
  rw [Nat.add_zero] at part
  rw [← Exec.read_slice,part,Exec.read_slice,List.drop_zero,EVM.read_write]

omit H in
/-- Bytes that have just been written. -/
theorem written (m d : Bytes) (a : Nat) : Exec.BytesAt (EVM.put m a d) a d := fun i lt => by
  rw [Exec.put_at (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]; congr 1; omega

omit H in
theorem known_fits {m xs : Bytes} {o : Nat} (h : Exec.BytesAt m o xs) : xs.length = 0 ∨ o + xs.length ≤ m.length := by
  by_cases some_ : 0 < xs.length
  · have := h.lt (i := xs.length-1) (by omega); omega
  · omega

omit H in
theorem known_slice {m xs : Bytes} {o : Nat} (h : Exec.BytesAt m o xs) : EVM.slice m o xs.length = xs := by
  have := h.part (o := 0) (n := xs.length) (.inl (by omega))
  rwa [Nat.add_zero,slice_self] at this

omit H in
/-- What is known about a stack with at least one word. -/
theorem Known.All.cons {t : Known} {ts : List Known} {xs : List Nat} (h : Known.All e g (t::ts) xs) :
    ∃ x ys, xs = x::ys ∧ t.Is e g x ∧ Known.All e g ts ys := by
  cases xs with
  | nil => exact h.elim
  | cons x ys => exact ⟨x,ys,rfl,h.1,h.2⟩

omit H in
theorem Byte.of {o pc : Nat} (b : UInt8) (code : j.ledger.code p.env.codeAt = R) (op : (R[pc]?.getD 0).toNat = o)
    (same : b.toNat = o := by rfl) : Byte p j pc b := by
  unfold Byte; rw [code]; exact UInt8.toNat_inj.mp (op.trans same.symm)

section Steps_
variable {pc pc' c c' o : Nat} {st st' : List Known} {xs xs' : List Nat} {m : Bytes} {cells : List (Nat × Nat)}
  {copy : Option Nat} {fee : Fee} {k : State}

/-- An instruction that leaves the memory alone. -/
theorem Follows.plain (go : Exact c (put p g ⟨pc,xs,m⟩ j) (put p (g-c) ⟨pc',xs',m⟩ k))
    (mem : ∀ c ∈ cells, Exec.BytesAt m c.1 (EVM.write 32 c.2)) (copied : ∀ o, copy = some o → Exec.BytesAt m o e.bytes)
    (all : Known.All e (g-c) st' xs') (le : c ≤ c' := by exact Nat.le_refl _) (same : Same j k := by exact .refl _)
    (still : tail = true → k = j := by exact fun _ => rfl) :
    Follows e tail p j g ⟨pc,xs,m⟩ ⟨pc,st,cells,copy,fee⟩ ⟨pc',st',cells,copy,fee.add c'⟩ :=
  ⟨c,g-c,_,k,go.goes,by rw [Fee.add_den]; dsimp only; omega,Nat.sub_le _ _,⟨rfl,all,mem,copied⟩,same,still⟩

omit H in
theorem Known.All.push {t : Known} {x : Nat} (all : Known.All e g st xs) (is : t.Is e (g-c) x) : Known.All e (g-c) (t::st) (x::xs) :=
  ⟨is,all.less (Nat.sub_le _ _)⟩

omit H in
theorem step_jump {a : Nat} {i : EVM.Input} (op : (R[pc]?.getD 0).toNat = 0x56) (to : a ∈ EVM.jumpdests R) :
    EVM.step R i ⟨pc,a::xs,m⟩ = .next 8 ⟨a,xs,m⟩ := by
  unfold EVM.step; dsimp only; rw [op]; exact ite_eq_left to

omit H in
theorem step_exp {i : EVM.Input} {x y : Nat} (op : (R[pc]?.getD 0).toNat = 0x0a) :
    EVM.step R i ⟨pc,x::y::xs,m⟩ = .next (10+50*EVM.byteLength y) ⟨pc+1,EVM.power x y::xs,m⟩ := by
  unfold EVM.step; dsimp only; rw [op]; rfl

omit H in
theorem step_swap {i : EVM.Input} {x y : Nat} (op : (R[pc]?.getD 0).toNat = o) (range : 0x90 ≤ o ∧ o ≤ 0x9f)
    (at_ : (x::xs)[o-0x8f]? = some y) :
    EVM.step R i ⟨pc,x::xs,m⟩ = .next 3 ⟨pc+1,((x::xs).set 0 y).set (o-0x8f) x,m⟩ := by
  exact Exec.pure_swap (f := ⟨pc,x::xs,m⟩) (n := o) (x := x) (y := y) (r := xs) op range.1 range.2 rfl at_

/-- The bytes that are passed on come into the memory. -/
theorem Follows.copied {dst : Nat} {src : Bytes} (bytes : e.bytes = src) (mem : ∀ c ∈ cells, Exec.BytesAt m c.1 (EVM.write 32 c.2))
    (act : step (put p g ⟨pc,dst::0::src.length::xs,m⟩ j) = World.Execution.copy (put p g ⟨pc,dst::0::src.length::xs,m⟩ j) src dst 0 src.length xs)
    (all : Known.All e g st' xs) (w : xs.length ≤ 1024) :
    Follows e tail p j g ⟨pc,dst::0::src.length::xs,m⟩ ⟨pc,st,cells,copy,fee⟩
      ⟨pc+1,st',cells.filter fun c => decide (c.1 + 32 ≤ dst),some dst,fee.copy dst⟩ := by
  obtain ⟨g',le,go⟩ := goes_copy act w
  rw [slice_self] at go
  subst bytes
  refine ⟨_,g',_,j,go,Fee.copy_den _ _ _,le,⟨rfl,all.less le,fun c h => ?_,fun o h => ?_⟩,.refl j,fun _ => rfl⟩
  · have ⟨h,away⟩ := List.mem_filter.mp h
    by_cases some_ : 0 < e.bytes.length
    · exact (mem c h).apart some_ (.inl (by rw [EVM.write_length]; exact of_decide_eq_true away))
    · rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos some_)]; exact mem c h
  · cases h; exact written _ _ _

omit H in
theorem Known.cell_mem {v : Known} {a : Nat} {c : Nat × Nat} (h : c ∈ (v.lit?.map (a,·)).toList) : ∃ n, v = .lit n ∧ c = (a,n) := by
  cases v with
  | lit n => exact ⟨n,rfl,List.mem_singleton.mp h⟩
  | _ => cases h

omit H in
theorem Known.word_is {v : Known} {a : Nat} (h : v.Is e g a) : (v.lit?.elim .any .word : Known).Is e g' (e.word a) := by
  cases v with
  | lit n => cases h; rfl
  | _ => trivial

omit H in
theorem Known.zero {v : Known} (h : v.Is e g 0) (is : v.lit?.isSome = true) : v = .lit 0 := by
  cases v with
  | lit n => cases h; rfl
  | _ => cases is

/-- One instruction does what `next` says. -/
theorem next_follows {ls : List Look} (is : l.Is e g cpu) (code : j.ledger.code p.env.codeAt = R) (of : e.Of tail p j)
    (h : l.next R (EVM.jumpdests R) tail = some ls) : ∃ l' ∈ ls, Follows e tail p j g cpu l l' := by
  obtain ⟨pc,st,cells,copy,fee⟩ := l
  obtain ⟨cpc,xs,m⟩ := cpu
  obtain ⟨here,all,mem,copied⟩ := is
  cases here
  unfold Look.next at h
  dsimp only at h all mem copied
  generalize op : (R[pc]?.getD 0).toNat = o at h
  split at h
  · cases h
  next short =>
  have len := all.length
  have op' : ((j.ledger.code p.env.codeAt)[pc]?.getD 0).toNat = o := by rw [code]; exact op
  split at h
  -- POP
  · cases h
    obtain ⟨x,ys1,rfl,_,r1⟩ := all.cons
    simp only [List.length_cons] at len short
    exact ⟨_,.head _,.plain (go_pop (.of 0x50 code op) (by omega)) mem copied (r1.less (Nat.sub_le _ _))⟩
  -- MLOAD
  · cases h
    obtain ⟨a,ys1,rfl,rfl,r1⟩ := all.cons
    simp only [List.length_cons] at len short
    have price := expand_le m a 32
    refine ⟨_,.head _,_,_,_,j,(exact_pure (by rw [code]; exact step_mload op) (by simp only [List.length_cons]; omega)).goes,
      by rw [Fee.add_den]; dsimp only; omega,Nat.sub_le _ _,
      ⟨rfl,r1.push ?_,fun c h => extended (n := 32) (mem c h) (by decide),fun o h => extended (n := 32) (copied o h) (by decide)⟩,.refl j,fun _ => rfl⟩
    unfold Look.cell
    cases found : cells.find? (·.1 = a) with
    | none => trivial
    | some c =>
      have at_ : c.1 = a := by simpa using List.find?_some found
      exact at_ ▸ cell_read (mem c (List.mem_of_find?_eq_some found))
  -- MSTORE
  · cases h
    obtain ⟨a,ys1,rfl,rfl,r1⟩ := all.cons
    obtain ⟨x,ys2,rfl,one,r2⟩ := r1.cons
    simp only [List.length_cons] at len short
    have price := expand_le m a 32
    have word : (EVM.write 32 x).length = 32 := EVM.write_length _ _
    refine ⟨_,.head _,_,_,_,j,(exact_pure (by rw [code]; exact step_mstore op) (by dsimp only; omega)).goes,
      by rw [Fee.add_den]; dsimp only; omega,Nat.sub_le _ _,⟨rfl,r2.less (Nat.sub_le _ _),fun c h => ?_,fun o h => ?_⟩,.refl j,fun _ => rfl⟩
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨n,rfl,rfl⟩ := Known.cell_mem h
        cases one; exact written _ _ _
      · have ⟨h,away⟩ := List.mem_filter.mp h
        exact (mem c h).apart (by rw [word]; decide) (by rw [word,EVM.write_length]; exact of_decide_eq_true away)
    · have ⟨h,away⟩ := Option.filter_eq_some_iff.mp h
      exact (copied o h).apart (by rw [word]; decide) (.inr (by rw [word]; exact of_decide_eq_true away))
  -- SLOAD
  · split at h
    · cases h
    next head =>
    cases h
    obtain ⟨a,ys1,rfl,one,r1⟩ := all.cons
    simp only [List.length_cons] at len short
    refine ⟨_,.head _,.plain (go_sload (.of 0x54 code op) (by omega)) mem copied (r1.push ?_)
      (by unfold EVM.Storage.sloadCost; split <;> decide) (glance_same _ _) (fun t => absurd t head)⟩
    exact congrFun (of.word (by simpa using head)) a ▸ Known.word_is one
  -- JUMP
  · split at h
    next to =>
      cases h
      obtain ⟨a,ys1,rfl,rfl,r1⟩ := all.cons
      simp only [List.length_cons] at len short
      exact ⟨_,.head _,.plain (exact_pure (by rw [code]; exact step_jump op (List.contains_iff_mem.mp to)) (by dsimp only; omega))
        mem copied (r1.less (Nat.sub_le _ _))⟩
    · cases h
  -- JUMPI
  · obtain ⟨a,ys1,rfl,rfl,r1⟩ := all.cons
    obtain ⟨x,ys2,rfl,one,r2⟩ := r1.cons
    simp only [List.length_cons] at len short
    have b : Byte p j pc 0x57 := .of 0x57 code op
    split at h
    next zero =>
      cases h
      subst zero
      cases one
      exact ⟨_,.head _,.plain (go_stay b (by omega)) mem copied (r2.less (Nat.sub_le _ _))⟩
    next some_ =>
    split at h
    next to =>
      have to : a ∈ EVM.jumpdests (j.ledger.code p.env.codeAt) := code ▸ List.contains_iff_mem.mp to
      by_cases zero : x = 0
      · subst zero
        split at h
        next is =>
          exact absurd (Known.zero one is) some_
        · cases h
          exact ⟨_,.head _,.plain (go_stay b (by omega)) mem copied (r2.less (Nat.sub_le _ _))⟩
      · have go := go_jump (g := g) (m := m) b (by omega : ys2.length ≤ 1024) zero to
        split at h
        · cases h; exact ⟨_,.head _,.plain go mem copied (r2.less (Nat.sub_le _ _))⟩
        · cases h; exact ⟨_,.tail _ (.head _),.plain go mem copied (r2.less (Nat.sub_le _ _))⟩
    · cases h
  -- ISZERO
  · cases h
    obtain ⟨x,ys1,rfl,one,r1⟩ := all.cons
    simp only [List.length_cons] at len short
    exact ⟨_,.head _,.plain (go_iszero (.of 0x15 code op) (by omega)) mem copied (r1.push (Known.map_is (one.less (Nat.sub_le _ _)) _))⟩
  -- NOT
  · cases h
    obtain ⟨x,ys1,rfl,one,r1⟩ := all.cons
    simp only [List.length_cons] at len short
    exact ⟨_,.head _,.plain (exact_pure (cost := 3) (cpu' := ⟨pc+1,(modulus-1-x)::ys1,m⟩)
      (by unfold EVM.step; dsimp only; rw [op']; rfl) (by simp only [List.length_cons]; omega))
      mem copied (r1.push (Known.map_is (one.less (Nat.sub_le _ _)) _))⟩
  -- EXP
  · cases h
    obtain ⟨x,ys1,rfl,rfl,r1⟩ := all.cons
    obtain ⟨y,ys2,rfl,rfl,r2⟩ := r1.cons
    simp only [List.length_cons] at len short
    exact ⟨_,.head _,.plain (exact_pure (by rw [code]; exact step_exp op) (by simp only [List.length_cons]; omega))
      mem copied (r2.push rfl)⟩
  -- JUMPDEST
  · cases h
    exact ⟨_,.head _,.plain (go_dest (.of 0x5b code op) (by omega)) mem copied (all.less (Nat.sub_le _ _))⟩
  -- PUSH0
  · cases h
    exact ⟨_,.head _,.plain (go_push0 (.of 0x5f code op) (by omega)) mem copied (all.push rfl)⟩
  -- GAS
  · cases h
    exact ⟨_,.head _,.plain (go_gas (.of 0x5a code op) (by omega)) mem copied (all.push (Nat.le_refl _))⟩
  -- CALLVALUE
  · cases h
    exact ⟨_,.head _,.plain (exact_pure (cost := 2) (cpu' := ⟨pc+1,p.env.value::xs,m⟩)
      (by unfold EVM.step; dsimp only; rw [op']; rfl) (by simp only [List.length_cons]; omega)) mem copied (all.push trivial)⟩
  -- CODESIZE
  · cases h
    exact ⟨_,.head _,.plain (exact_pure (cost := 2) (cpu' := ⟨pc+1,(j.ledger.code p.env.codeAt).length::xs,m⟩)
      (by unfold EVM.step; dsimp only; rw [op']; rfl) (by simp only [List.length_cons]; omega)) mem copied (all.push trivial)⟩
  -- CALLDATALOAD
  · cases h
    obtain ⟨x,ys1,rfl,_,r1⟩ := all.cons
    simp only [List.length_cons] at len short
    exact ⟨_,.head _,.plain (go_word (.of 0x35 code op) (by omega)) mem copied (r1.push trivial)⟩
  -- CALLER
  · cases h
    exact ⟨_,.head _,.plain (exact_step (Exec.step_caller (opcode_of (.of 0x33 code op))) (by simp only [List.length_cons]; dsimp only [put]; omega))
      mem copied (all.push trivial)⟩
  -- CALLDATASIZE
  · cases h
    refine ⟨_,.head _,.plain (go_size (.of 0x36 code op) (by omega)) mem copied (all.push ?_)⟩
    cases tail with
    | true => trivial
    | false => exact congrArg List.length of.bytes.symm
  -- RETURNDATASIZE
  · cases h
    refine ⟨_,.head _,.plain (go_answer (.of 0x3d code op) (by omega)) mem copied (all.push ?_)⟩
    cases tail with
    | true => exact congrArg List.length of.bytes.symm
    | false => exact congrArg List.length (of.before rfl)
  -- CALLDATACOPY
  · split at h
    · cases h
    next head =>
    cases h
    obtain ⟨a,ys1,rfl,rfl,r1⟩ := all.cons
    obtain ⟨z,ys2,rfl,rfl,r2⟩ := r1.cons
    obtain ⟨n,ys3,rfl,rfl,r3⟩ := r2.cons
    simp only [List.length_cons] at len short
    have bytes : e.bytes = p.env.data := by rw [of.bytes,ite_eq_right head]
    rw [bytes]
    exact ⟨_,.head _,.copied bytes mem (step_calldatacopy (opcode_of (.of 0x37 code op)) rfl) r3 (by omega)⟩
  -- RETURNDATACOPY
  · split at h
    next done =>
      cases h
      obtain ⟨a,ys1,rfl,rfl,r1⟩ := all.cons
      obtain ⟨z,ys2,rfl,rfl,r2⟩ := r1.cons
      obtain ⟨n,ys3,rfl,rfl,r3⟩ := r2.cons
      simp only [List.length_cons] at len short
      have bytes : e.bytes = p.returnData := by rw [of.bytes,ite_eq_left done]
      rw [bytes]
      exact ⟨_,.head _,.copied bytes mem (step_returndatacopy (opcode_of (.of 0x3e code op)) rfl (by rw [Nat.zero_add]; exact Nat.le_refl _))
        r3 (by omega)⟩
    · cases h
  -- PUSH, DUP, SWAP and arithmetic
  · split at h
    next push =>
      cases h
      refine ⟨_,.head _,.plain (exact_pure (by rw [code]; exact Exec.pure_push (f := ⟨pc,xs,m⟩) op push.1 push.2) (by simp only [List.length_cons]; omega))
        mem copied (all.push rfl)⟩
    split at h
    next dup =>
      obtain ⟨t,at_,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      obtain ⟨x,at_,one⟩ := all.get at_
      exact ⟨_,.head _,.plain (exact_pure (by rw [code]; exact Exec.pure_dup (f := ⟨pc,xs,m⟩) op dup.1 dup.2 at_)
        (by simp only [List.length_cons]; omega)) mem copied (all.push (one.less (Nat.sub_le _ _)))⟩
    split at h
    next swap =>
      split at h
      · obtain ⟨t,at_,h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        obtain ⟨y,at_,one⟩ := all.get at_
        obtain ⟨x,ys1,rfl,top,_⟩ := all.cons
        have act := step_swap (i := ⟨p.env.data,p.env.value⟩) (m := m) op swap at_
        rw [← code] at act
        -- Otherwise the kernel counts from the number of the instruction.
        generalize o-0x8f = k at act ⊢
        have new := Known.All.less (Known.All.set (Known.All.set all one 0) top k) (Nat.sub_le g 3)
        exact ⟨_,.head _,.plain (exact_pure act (by simp only [List.length_set]; omega)) mem copied new⟩
      · cases h
    split at h
    · rename Exec.binOp _ = some _ => bin
      cases h
      obtain ⟨x,ys2,rfl,one,r2⟩ := all.cons
      obtain ⟨y,ys3,rfl,two,r3⟩ := r2.cons
      simp only [List.length_cons] at len short
      exact ⟨_,.head _,.plain (exact_pure (by rw [code]; exact Exec.pure_bin (f := ⟨pc,x::y::ys3,m⟩) (by rw [op]; exact bin) rfl)
        (by simp only [List.length_cons]; omega)) mem copied
        (r3.push (Known.mix_is (one.less (Nat.sub_le _ _)) (two.less (Nat.sub_le _ _)) _))⟩
    · cases h

end Steps_

/-! ### Whole ways -/

/-- The machine comes to a place that `stop` accepts. -/
structure Comes (e : Load) (tail : Bool) (p : Process) (j : State) (g : Nat) (cpu : EVM.Frame) (l : Look) (stop : Look → Bool)
    (c g' : Nat) (cpu' : EVM.Frame) (k : State) (l' : Look) : Prop where
  stop : stop l' = true
  go : Goes c (put p g cpu j) (put p g' cpu' k)
  fee : l.fee.den e.bytes.length + c ≤ l'.fee.den e.bytes.length
  is : l'.Is e g' cpu'
  same : Same j k
  still : tail = true → k = j

theorem walks_come {stop : Look → Bool} {n : Nat} (is : l.Is e g cpu) (code : j.ledger.code p.env.codeAt = R) (of : e.Of tail p j)
    (h : walks R (EVM.jumpdests R) tail stop n l = true) : ∃ c g' cpu' k l', Comes e tail p j g cpu l stop c g' cpu' k l' := by
  induction n generalizing l g cpu j with
  | zero => cases h
  | succ n ih =>
    rw [walks,Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0,g,cpu,j,l,h,.refl _,Nat.le_refl _,is,.refl j,fun _ => rfl⟩
    split at h
    · cases h
    next ls next_ =>
    obtain ⟨l',mem,c,g',cpu',k,go,fee,_,is',same,still⟩ := next_follows is code of next_
    have code' : k.ledger.code p.env.codeAt = R := by rw [same.ledger]; exact code
    have of' : e.Of tail p k := ⟨of.bytes,fun t => by rw [same.ledger]; exact of.word t,of.before⟩
    obtain ⟨c',g'',cpu'',k',l'',one⟩ := ih is' code' of' (List.all_eq_true.mp h l' mem)
    exact ⟨c+c',g'',cpu'',k',l'',one.stop,go.trans one.go,by have := one.fee; omega,one.is,same.trans one.same,
      fun t => (one.still t).trans (still t)⟩

variable {F : Front} {pc : Nat} {st : List Known} {xs : List Nat}

/-- Behind the call the frame ends with the answer of the other code. -/
theorem Front.closes {me : Address} (all : Known.All e g st xs)
    (h : ∀ ok, walks R (EVM.jumpdests R) true (F.ends R ok) Front.steps
      {pc := pc, st := .lit (if ok then 1 else 0)::st.map Known.keep} = true) :
    Closes R me pc xs F.after.den passed id := by
  intro r g₂ m J ok code _
  have is : Look.Is {pc := pc, st := .lit (if ok then 1 else 0)::st.map Known.keep} ⟨r.returnData,fun _ => 0⟩ g₂
      ⟨pc,(if ok then 1 else 0)::xs,m⟩ := ⟨rfl,⟨rfl,all.keep⟩,nofun,nofun⟩
  obtain ⟨c,g',⟨cpc,cst,cm⟩,k,l,one⟩ := walks_come (tail := true) (p := r) (j := J) is code ⟨rfl,nofun,nofun⟩ (h ok)
  cases one.still rfl
  have stop := one.stop
  unfold Front.ends at stop
  obtain ⟨op,stop⟩ := Bool.and_eq_true_iff.mp stop
  split at stop
  next o s look =>
    obtain ⟨copy,fee⟩ := Bool.and_eq_true_iff.mp stop
    obtain ⟨here,all,_,copied⟩ := one.is
    cases here
    rw [look] at all
    obtain ⟨a,ys,rfl,rfl,r1⟩ := all.cons
    obtain ⟨n,zs,rfl,rfl,r2⟩ := r1.cons
    have copied := copied a (by simpa using copy)
    have code' : (J.ledger.code r.env.codeAt) = R := code
    refine ⟨_,g',one.go.more ?_,rfl,(ends_with (.of (if ok then 0xf3 else 0xfd) code' (o := (if ok then 0xf3 else 0xfd : UInt8).toNat)
      (congrArg UInt8.toNat (eq_of_beq op))) (by cases ok <;> simp) (known_fits copied)).trans ?_⟩
    · have := one.fee; have := Fee.le_den fee r.returnData.length
      dsimp only at *; omega
    · rw [known_slice copied]; cases ok <;> rfl
  · cases stop

omit H in
theorem Known.at_site {t : Known} {w : Nat} {s : Site} (h : t.Is e g w) (site : t.site = some s) : Fin.ofNat (2^160) w = s.at e.word := by
  cases t <;> cases site
  · cases h; rfl
  · cases h; rfl
  · cases h; exact Fin.ext (Nat.mod_mod _ _)

/-- A call of an account with this code is a call of the code at `site`. -/
theorem Front.passes {j : State} {f : Frame} {me : Address} (h : F.checks R = true) (own : Own me f)
    (native : precompile me = false) (code : j.ledger.code me = R) :
    let x := F.site.at (j.ledger.state.current me)
    ∃ K, Same j K ∧ ((∃ a, run j f = some a ∧ Relay j K f x f.data (F.before.den f.data.length) F.after.den passed id a) ∨
      Lost j K f x f.data) := by
  intro x
  obtain ⟨owner,here⟩ := own
  have code' : j.ledger.code (start j f).env.codeAt = R := by change j.ledger.code f.codeAt = R; rw [here]; exact code
  obtain ⟨c,g',⟨cpc,cst,m⟩,K,l,one⟩ := walks_come (e := ⟨f.data,j.ledger.state.current me⟩) (tail := false) (p := start j f) (j := j)
    (g := f.gas) (cpu := ⟨0,[],[]⟩) (l := {pc := 0}) ⟨rfl,trivial,nofun,nofun⟩ code'
    ⟨rfl,fun _ => by change _ = j.ledger.state.current f.owner; rw [owner],fun _ => rfl⟩ h
  refine ⟨K,one.same,?_⟩
  have stop := one.stop
  unfold Front.hands at stop
  obtain ⟨op,stop⟩ := Bool.and_eq_true_iff.mp stop
  split at stop
  next t o u s look =>
    simp only [Bool.and_eq_true,beq_iff_eq] at stop
    obtain ⟨⟨⟨site,copy⟩,fee⟩,ends⟩ := stop
    obtain ⟨at_,all,_,copied⟩ := one.is
    cases at_
    rw [look] at all
    obtain ⟨q,y1,rfl,gas,r1⟩ := all.cons
    obtain ⟨w,y2,rfl,to,r2⟩ := r1.cons
    obtain ⟨a,y3,rfl,rfl,r3⟩ := r2.cons
    obtain ⟨n,y4,rfl,rfl,r4⟩ := r3.cons
    obtain ⟨oo,y5,rfl,_,r5⟩ := r4.cons
    obtain ⟨z,y6,rfl,rfl,r6⟩ := r5.cons
    have copied : Exec.BytesAt m a f.data := copied a copy
    have same : K.ledger.code = j.ledger.code := by rw [one.same.ledger]
    have all := relay (D := []) (K := K) (after := F.after.den) (verdict := passed) (world := id) (by rw [here]; exact native) owner
      code' same (one.go.more (d := F.before.den f.data.length) ?_) gas
      (.of 0xf4 (by rw [same]; exact code') (congrArg UInt8.toNat (eq_of_beq op))) (known_fits copied)
      (F.closes r6 fun ok => List.all_eq_true.mp ends ok (by cases ok <;> simp)) (fun _ _ => rfl)
    · rw [known_slice copied,Known.at_site to site] at all
      exact all
    · have := one.fee; have := Fee.le_den fee f.data.length
      dsimp only at *; omega
  · cases stop

end Hence.Core.Sound

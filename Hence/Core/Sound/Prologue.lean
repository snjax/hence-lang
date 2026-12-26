import Hence.Core.Sound.Twin
import Hence.World.ExecutionOps

/-! The fixed code in front of every contract that can be replaced.

backend/core/upgrade.py writes it. The word at `seatSlot` names the version
that runs and the address of its code. The first part looks at this word and,
if a later version runs, hands the whole call to its code. The second part ends
the method that upgrades: it hands the same call to the next code and fails
unless a later version has taken over. The checker reads the code with one byte
changed in each part, see `mask`. Here is what the real bytes do. -/
namespace Hence.Core.Sound
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution

/-- The last word below the hashed region. -/
@[irreducible] def seatSlot : Nat := 2^161 - 1

/-- The code before the dispatcher of version `n`. -/
def prologue (n : Nat) : Bytes := [
  0x74,0x01,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff,
  0xff,0xff,0xff,0xff,0xff,0xff,0x54,0x80,0x60,0xa0,0x1c,0x60,UInt8.ofNat n,0x10,0x15,0x60,
  0x74,0x57,0x5f,0x5f,0x36,0x5f,0x5f,0x37,0x36,0x5f,0x84,0x5a,0xf4,0x3d,0x5f,0x5f,
  0x3e,0x5f,0x3d,0x91,0x60,0x38,0x57,0xfd,0x5b,0xf3,0x5b,0x5f,0x5f,0x60,0x24,0x5f,
  0x60,0x24,0x5f,0x5f,0x37,0x60,0x04,0x35,0x5a,0xf4,0x74,0x01,0xff,0xff,0xff,0xff,
  0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff,
  0x54,0x60,0xa0,0x1c,0x60,UInt8.ofNat n,0x10,0x16,0x60,0x72,0x57,0x3d,0x5f,0x5f,0x3e,0x3d,
  0x5f,0xfd,0x5b,0x00,0x5b,0x50]

/-- Where the checker sees the end of a call instead of a call to other code. -/
def mask (bs : Bytes) : Bytes := (bs.set 36 0xfd).set 59 0

variable {R : Bytes} {n : Nat}

theorem prologue_byte {k : Nat} (pre : R.take k = (prologue n).take k) {i : Nat} (low : i < k) :
    R[i]?.getD 0 = (prologue n)[i]?.getD 0 := by
  rw [← List.getElem?_take_of_lt low,pre,List.getElem?_take_of_lt low]

theorem read_take (k : Nat) (bs : Bytes) : EVM.read k (bs.take k) = EVM.read k bs := by
  induction k generalizing bs with
  | zero => rfl
  | succ k ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      rw [List.take_succ_cons]
      change b.toNat * 256^k + EVM.read k (bs.take k) = b.toNat * 256^k + EVM.read k bs
      rw [ih]

theorem prologue_read {l : Nat} (pre : R.take l = (prologue n).take l) {i k : Nat} (low : i + k ≤ l) :
    EVM.read k (R.drop i) = EVM.read k ((prologue n).drop i) := by
  have h (S : Bytes) : ((S.take l).drop i).take k = (S.drop i).take k := by
    rw [List.drop_take,List.take_take,Nat.min_eq_left (by omega)]
  rw [← read_take k (R.drop i),← read_take k ((prologue n).drop i),← h R,← h (prologue n),pre]

/-! ### Steps with their price -/

/-- `p` with other gas, another place and another world. -/
def put (p : Process) (g : Nat) (cpu : EVM.Frame) (j : State) : Process :=
  {p with env := {p.env with gas := g}, cpu, journal := j}

variable [H : Hash] {p q r : Process} {g c d pc x y z : Nat} {st : List Nat} {m : Bytes} {j k : State}

/-- `p` arrives at `q` for at most `c` gas, or it had less and fails before. -/
inductive Goes (c : Nat) (p q : Process) : Prop where
  | on (steps : Steps p q) (paid : p.env.gas ≤ q.env.gas + c)
  | out (r : Process) (steps : Steps p r) (stop : step r = .halt .exception 0) (low : p.env.gas < c)

theorem Goes.refl (p : Process) : Goes 0 p p := .on (.refl p) (Nat.le_refl _)

theorem Goes.trans (a : Goes c p q) (b : Goes d q r) : Goes (c+d) p r := by
  cases a with
  | out s steps stop low => exact .out s steps stop (by omega)
  | on steps paid => cases b with
    | on steps' paid' => exact .on (steps.trans steps') (by omega)
    | out s steps' stop low => exact .out s (steps.trans steps') stop (by omega)

theorem Goes.more (a : Goes c p q) (le : c ≤ d) : Goes d p q := by
  cases a with
  | out s steps stop low => exact .out s steps stop (by omega)
  | on steps paid => exact .on steps (by omega)

/-- What `p` comes to, if `q` ends somehow. -/
theorem Goes.eval (a : Goes c p q) (j : State) :
    eval j p = eval j q ∨ p.env.gas < c ∧ eval j p = some ⟨j,.exception,0,p.observations⟩ := by
  cases a with
  | on steps _ => exact .inl (steps.eval j)
  | out r steps stop low =>
    refine .inr ⟨low,(steps.eval j).trans ((halt stop j).trans ?_)⟩
    have : r.observations = p.observations := by
      clear stop low
      induction steps with
      | refl => rfl
      | next act _ ih => exact ih.trans (historyNext act)
    rw [← this]; rfl

/-- `p` arrives at `q` for exactly `c` gas, and with less it fails. -/
structure Exact (c : Nat) (p q : Process) : Prop where
  on : c ≤ p.env.gas → Steps p q
  out : p.env.gas < c → ∃ r, Steps p r ∧ step r = .halt .exception 0
  left : q.env.gas = p.env.gas - c

theorem Exact.trans (a : Exact c p q) (b : Exact d q r) : Exact (c+d) p r where
  on enough := (a.on (by omega)).trans (b.on (by rw [a.left]; omega))
  out low := by
    by_cases first : p.env.gas < c
    · exact a.out first
    · obtain ⟨s,steps,stop⟩ := b.out (by rw [a.left]; omega)
      exact ⟨s,(a.on (by omega)).trans steps,stop⟩
  left := by rw [b.left,a.left,Nat.sub_sub]

theorem Exact.goes (a : Exact c p q) : Goes c p q := by
  by_cases low : p.env.gas < c
  · obtain ⟨r,steps,stop⟩ := a.out low
    exact .out r steps stop low
  · exact .on (a.on (by omega)) (by rw [a.left]; omega)

theorem exact_step {cost : Nat} {cpu cpu' : EVM.Frame}
    (act : step (put p g cpu j) = advance (put p g cpu j) cost 0 cpu' k)
    (width : cpu'.stack.length ≤ 1024) : Exact cost (put p g cpu j) (put p (g-cost) cpu' k) where
  on enough := .next (act.trans (ite_eq_right (by
    rintro (h | h | h)
    · exact Nat.not_lt.mpr enough h
    · exact Nat.not_lt_zero _ h
    · exact Nat.not_lt.mpr width h))) (.refl _)
  out low := ⟨_,.refl _,act.trans (ite_eq_left (.inl low))⟩
  left := rfl

/-- The same price, written in another way. -/
theorem Exact.at {g' : Nat} {cpu : EVM.Frame} (a : Exact c p (put r g' cpu j)) (e : c = d) :
    Exact d p (put r (p.env.gas-d) cpu j) := by
  subst e
  have : g' = p.env.gas - c := a.left
  exact this ▸ a

theorem goes_step {cost guard : Nat} {cpu cpu' : EVM.Frame}
    (act : step (put p g cpu j) = advance (put p g cpu j) cost guard cpu' k) (le : cost ≤ c) (safe : guard ≤ c)
    (width : cpu'.stack.length ≤ 1024) : Goes c (put p g cpu j) (put p (g-cost) cpu' k) := by
  by_cases low : g < cost ∨ g < guard
  · refine .out _ (.refl _) (act.trans ?_) (show g < c by omega)
    exact ite_eq_left (low.elim .inl fun h => .inr (.inl h))
  · refine .on (.next (act.trans ?_) (.refl _)) (show g ≤ g - cost + c by omega)
    exact ite_eq_right fun h => h.elim (fun h => low (.inl h)) fun h => h.elim (fun h => low (.inr h)) (Nat.not_lt.mpr width)

theorem exact_pure {cost : Nat} {cpu cpu' : EVM.Frame}
    (act : EVM.step (j.ledger.code p.env.codeAt) ⟨p.env.data,p.env.value⟩ cpu = .next cost cpu')
    (width : cpu'.stack.length ≤ 1024) : Exact cost (put p g cpu j) (put p (g-cost) cpu' j) :=
  exact_step (step_pure (p := put p g cpu j) act) width

/-- The byte at `pc` in the code that `put p g cpu j` runs. -/
def Byte (p : Process) (j : State) (pc : Nat) (b : UInt8) : Prop := (j.ledger.code p.env.codeAt)[pc]?.getD 0 = b

local macro "one " h:term : tactic => `(tactic| (
  refine exact_pure ?_ (by simp only [List.length_cons] at *; omega)
  unfold EVM.step; dsimp only; rw [show _ = _ from $h]; first | rfl | skip))

theorem go_push0 (b : Byte p j pc 0x5f) (w : st.length < 1024) :
    Exact 2 (put p g ⟨pc,st,m⟩ j) (put p (g-2) ⟨pc+1,0::st,m⟩ j) := by one b
theorem go_dup1 (b : Byte p j pc 0x80) (w : st.length + 1 < 1024) :
    Exact 3 (put p g ⟨pc,x::st,m⟩ j) (put p (g-3) ⟨pc+1,x::x::st,m⟩ j) := by one b
theorem go_dup5 {a b' c' d' : Nat} (b : Byte p j pc 0x84) (w : st.length + 5 < 1024) :
    Exact 3 (put p g ⟨pc,a::b'::c'::d'::x::st,m⟩ j) (put p (g-3) ⟨pc+1,x::a::b'::c'::d'::x::st,m⟩ j) := by one b
theorem go_swap2 (b : Byte p j pc 0x91) (w : st.length + 3 ≤ 1024) :
    Exact 3 (put p g ⟨pc,x::y::z::st,m⟩ j) (put p (g-3) ⟨pc+1,z::y::x::st,m⟩ j) := by one b
theorem go_shr (b : Byte p j pc 0x1c) (w : st.length < 1024) :
    Exact 3 (put p g ⟨pc,x::y::st,m⟩ j) (put p (g-3) ⟨pc+1,(y >>> x)::st,m⟩ j) := by one b
theorem go_lt (b : Byte p j pc 0x10) (w : st.length < 1024) :
    Exact 3 (put p g ⟨pc,x::y::st,m⟩ j) (put p (g-3) ⟨pc+1,EVM.flag (x < y)::st,m⟩ j) := by one b
theorem go_iszero (b : Byte p j pc 0x15) (w : st.length < 1024) :
    Exact 3 (put p g ⟨pc,x::st,m⟩ j) (put p (g-3) ⟨pc+1,EVM.flag (x = 0)::st,m⟩ j) := by one b
theorem go_and (b : Byte p j pc 0x16) (w : st.length < 1024) :
    Exact 3 (put p g ⟨pc,x::y::st,m⟩ j) (put p (g-3) ⟨pc+1,(x &&& y)::st,m⟩ j) := by one b
theorem go_pop (b : Byte p j pc 0x50) (w : st.length ≤ 1024) :
    Exact 2 (put p g ⟨pc,x::st,m⟩ j) (put p (g-2) ⟨pc+1,st,m⟩ j) := by one b
theorem go_dest (b : Byte p j pc 0x5b) (w : st.length ≤ 1024) :
    Exact 1 (put p g ⟨pc,st,m⟩ j) (put p (g-1) ⟨pc+1,st,m⟩ j) := by one b
theorem go_size (b : Byte p j pc 0x36) (w : st.length < 1024) :
    Exact 2 (put p g ⟨pc,st,m⟩ j) (put p (g-2) ⟨pc+1,p.env.data.length::st,m⟩ j) := by one b
theorem go_word (b : Byte p j pc 0x35) (w : st.length < 1024) :
    Exact 3 (put p g ⟨pc,x::st,m⟩ j) (put p (g-3) ⟨pc+1,EVM.read 32 (p.env.data.drop x)::st,m⟩ j) := by one b
theorem go_stay (b : Byte p j pc 0x57) (w : st.length ≤ 1024) :
    Exact 10 (put p g ⟨pc,x::0::st,m⟩ j) (put p (g-10) ⟨pc+1,st,m⟩ j) := by one b
theorem go_jump (b : Byte p j pc 0x57) (w : st.length ≤ 1024) (t : y ≠ 0)
    (to : x ∈ EVM.jumpdests (j.ledger.code p.env.codeAt)) :
    Exact 10 (put p g ⟨pc,x::y::st,m⟩ j) (put p (g-10) ⟨x,st,m⟩ j) := by
  one b
  change (if y = 0 then _ else if x ∈ EVM.jumpdests _ then _ else _) = _
  rw [ite_eq_right t,ite_eq_left to]

/-- PUSH1 to PUSH32. -/
theorem go_push {k : Nat} {b : UInt8} (b' : Byte p j pc b) (w : st.length < 1024) (big : EVM.width b.toNat = k)
    (some_ : 0 < k) (x : Nat) (v : EVM.read k ((j.ledger.code p.env.codeAt).drop (pc+1)) = x) :
    Exact 3 (put p g ⟨pc,st,m⟩ j) (put p (g-3) ⟨pc+1+k,x::st,m⟩ j) := by
  subst big v
  refine exact_pure ?_ (by simp only [List.length_cons]; omega)
  have range : 0x60 ≤ b.toNat ∧ b.toNat ≤ 0x7f := by
    unfold EVM.width at some_
    split at some_
    · assumption
    · omega
  unfold EVM.step
  dsimp only
  rw [show _ = _ from b']
  split <;> first
    | (rename_i e _ _ _ ; omega)
    | (rename_i e _ _ ; omega)
    | (rename_i e _ ; omega)
    | (rename_i e ; omega)
    | exact ite_eq_left some_

/-- The word `x` of `a` has been read, which only makes it cheaper. -/
def glance (j : State) (a : Address) (x : Nat) : State :=
  {j with warmSlot := fun b => if b = a then (fun y => if y = x then true else j.warmSlot a y) else j.warmSlot b}

omit H in
theorem glance_eq (j : State) (a : Address) (x : Nat) : patch j a ((project j a).touch x) = glance j a x := by
  have h : (fun b => if b = a then j.ledger.state.current a else j.ledger.state.current b) = j.ledger.state.current := by
    funext b; split
    · next e => rw [e]
    · rfl
  unfold patch project EVM.Storage.State.touch glance
  dsimp only
  rw [h]

theorem go_sload (b : Byte p j pc 0x54) (w : st.length < 1024) : Exact (EVM.Storage.sloadCost (j.warmSlot p.env.owner x)) (put p g ⟨pc,x::st,m⟩ j)
    (put p (g - EVM.Storage.sloadCost (j.warmSlot p.env.owner x))
      ⟨pc+1,j.ledger.state.current p.env.owner x::st,m⟩ (glance j p.env.owner x)) := by
  rw [← glance_eq]
  refine exact_step (step_local (p := put p g ⟨pc,x::st,m⟩ j) rfl ?_) (by simp only [List.length_cons]; omega)
  change EVM.Storage.step (j.ledger.code p.env.codeAt) _ _ _ _ = _
  unfold EVM.Storage.step EVM.step
  dsimp only [put]
  rw [show _ = _ from b]
  rfl

omit H in
theorem opcode_of {b : UInt8} (b' : Byte p j pc b) : opcode (put p g ⟨pc,st,m⟩ j) = b.toNat := by
  unfold opcode
  exact congrArg UInt8.toNat b'

theorem step_calldatacopy {dst off n : Nat} (op : opcode p = 0x37) (arg : p.cpu.stack = dst::off::n::st) :
    step p = copy p p.env.data dst off n st := by
  unfold opcode at op
  rw [step,EVM.Storage.step,EVM.step]
  dsimp only
  rw [op]
  change extra p = _
  rw [extra]
  dsimp only
  rw [op,arg] <;> rfl

theorem step_returndatacopy {dst off n : Nat} (op : opcode p = 0x3e) (arg : p.cpu.stack = dst::off::n::st)
    (all : off + n ≤ p.returnData.length) : step p = copy p p.returnData dst off n st := by
  unfold opcode at op
  rw [step,EVM.Storage.step,EVM.step]
  dsimp only
  rw [op]
  change extra p = _
  rw [extra]
  dsimp only
  rw [op,arg]
  exact ite_eq_right (Nat.not_lt.mpr all)

theorem go_gas (b : Byte p j pc 0x5a) (w : st.length < 1024) :
    Exact 2 (put p g ⟨pc,st,m⟩ j) (put p (g-2) ⟨pc+1,(g-2)::st,m⟩ j) := by
  exact exact_step (step_gas (opcode_of b)) (by simp only [List.length_cons]; omega)

theorem go_answer (b : Byte p j pc 0x3d) (w : st.length < 1024) :
    Exact 2 (put p g ⟨pc,st,m⟩ j) (put p (g-2) ⟨pc+1,p.returnData.length::st,m⟩ j) := by
  exact exact_step (step_returndatasize (opcode_of b)) (by simp only [List.length_cons]; omega)

omit H in
/-- What the memory costs that `n` bytes at `off` need. -/
theorem expand_le (m : Bytes) (off n : Nat) : EVM.expand m off n ≤ EVM.memCost (off+n) := by
  unfold EVM.expand; split
  · exact Nat.zero_le _
  · exact Nat.sub_le _ _

theorem goes_copy {src : Bytes} {dst off n : Nat} (act : step (put p g ⟨pc,dst::off::n::st,m⟩ j) =
      copy (put p g ⟨pc,dst::off::n::st,m⟩ j) src dst off n st) (w : st.length ≤ 1024) :
    ∃ g', g' ≤ g ∧ Goes (3 + 3*EVM.words n + EVM.memCost (dst+n)) (put p g ⟨pc,dst::off::n::st,m⟩ j)
      (put p g' ⟨pc+1,st,EVM.put m dst (EVM.slice src off n)⟩ j) := by
  have le := expand_le m dst n
  refine ⟨g - (3 + 3*EVM.words n + EVM.expand m dst n),Nat.sub_le _ _,goes_step (guard := 0) (act.trans ?_) (by omega) (Nat.zero_le _) w⟩
  unfold copy
  change (if g < 3 + 3*EVM.words n + EVM.expand m dst n then _ else _) = _
  split
  · next h => exact (ite_eq_left (.inl h)).symm
  · rfl

theorem go_input {dst off n : Nat} (b : Byte p j pc 0x37) (w : st.length ≤ 1024) :
    ∃ g', Goes (3 + 3*EVM.words n + EVM.memCost (dst+n)) (put p g ⟨pc,dst::off::n::st,m⟩ j)
      (put p g' ⟨pc+1,st,EVM.put m dst (EVM.slice p.env.data off n)⟩ j) := by
  exact (goes_copy (step_calldatacopy (opcode_of b) rfl) w).imp fun _ h => h.2

theorem go_fetch {dst off n : Nat} (b : Byte p j pc 0x3e) (w : st.length ≤ 1024) (all : off + n ≤ p.returnData.length) :
    ∃ g', Goes (3 + 3*EVM.words n + EVM.memCost (dst+n)) (put p g ⟨pc,dst::off::n::st,m⟩ j)
      (put p g' ⟨pc+1,st,EVM.put m dst (EVM.slice p.returnData off n)⟩ j) := by
  exact (goes_copy (step_returndatacopy (opcode_of b) rfl all) w).imp fun _ h => h.2

/-- Nothing but the price of later accesses has changed. -/
structure Same (j k : State) : Prop where
  ledger : k.ledger = j.ledger
  depth : k.depth = j.depth

omit H in
theorem Same.refl (j : State) : Same j j := ⟨rfl,rfl⟩
omit H in
theorem Same.trans {l : State} (a : Same j k) (b : Same k l) : Same j l :=
  ⟨b.ledger.trans a.ledger,b.depth.trans a.depth⟩
omit H in
theorem glance_same (a : Address) (x : Nat) : Same j (glance j a x) := ⟨rfl,rfl⟩

/-! ### The first part -/

/-- The word that names the running version and the address of its code. -/
def seatOf (j : State) (a : Address) : Nat := j.ledger.state.current a seatSlot

/-- What a contract with this code needs of the test on its bytes. The checked code agrees with the prologue
    only up to the first call. -/
structure Fronted (R : Bytes) (n : Nat) (k : Nat := 118) : Prop where
  pre : R.take k = (prologue n).take k
  small : n < 256
  dests : ∀ d ∈ [56,114,116], d ∈ EVM.jumpdests R

omit H in
theorem Fronted.byte {l : Nat} (h : Fronted R n l) (code : j.ledger.code p.env.codeAt = R) (i : Nat) (b : UInt8)
    (e : (prologue n)[i]?.getD 0 = b) (low : i < l := by decide) : Byte p j i b := by
  unfold Byte; rw [code,prologue_byte h.pre low,e]

omit H in
theorem Fronted.imm {l : Nat} (h : Fronted R n l) (code : j.ledger.code p.env.codeAt = R) (i k x : Nat)
    (e : EVM.read k ((prologue n).drop i) = x) (low : i + k ≤ l := by decide) :
    EVM.read k ((j.ledger.code p.env.codeAt).drop i) = x := by
  rw [code,prologue_read h.pre low,e]

omit H in
theorem Fronted.to {l : Nat} (h : Fronted R n l) (code : j.ledger.code p.env.codeAt = R) {d : Nat}
    (e : d ∈ [56,114,116] := by decide) : d ∈ EVM.jumpdests (j.ledger.code p.env.codeAt) := code ▸ h.dests d e

omit H in
theorem Fronted.head (h : Fronted R n) : Fronted R n 36 :=
  ⟨by have := congrArg (List.take 36) h.pre; rwa [List.take_take,List.take_take] at this,h.small,h.dests⟩

/-- The price of the test. -/
def headPrice (warm : Bool) (later : Prop) [Decidable later] : Nat :=
  3 + (EVM.Storage.sloadCost warm + (3 + (3 + (3 + (3 + (3 + (3 + (3 + (10 + if later then 4 else 0)))))))))

omit H in
theorem headPrice_le (warm : Bool) (later : Prop) [Decidable later] : headPrice warm later ≤ 2138 := by
  unfold headPrice EVM.Storage.sloadCost; split <;> split <;> decide

omit H in
theorem seat_imm (n : Nat) : EVM.read 21 ((prologue n).drop 1) = seatSlot ∧
    EVM.read 21 ((prologue n).drop 75) = seatSlot := by
  have word : EVM.read 21 (0x01 :: List.replicate 20 0xff) = seatSlot := by unfold seatSlot; decide
  constructor <;> rw [← read_take] <;> exact word

omit H in
theorem small_imm (n : Nat) (small : n < 256) : EVM.read 1 ((prologue n).drop 28) = n ∧
    EVM.read 1 ((prologue n).drop 101) = n := by
  have h : (UInt8.ofNat n).toNat * 256^0 + 0 = n := by
    rw [UInt8.toNat_ofNat']; omega
  exact ⟨h,h⟩

/-- The version is compared before anything else happens. -/
theorem head_goes (h : Fronted R n 36) (code : j.ledger.code p.env.codeAt = R) :
    Exact (headPrice (j.warmSlot p.env.owner seatSlot) (n < seatOf j p.env.owner >>> 160)) (put p g ⟨0,[],[]⟩ j)
      (put p (g - headPrice (j.warmSlot p.env.owner seatSlot) (n < seatOf j p.env.owner >>> 160)) (if n < seatOf j p.env.owner >>> 160 then
      ⟨36,[0,0,seatOf j p.env.owner],[]⟩ else ⟨116,[seatOf j p.env.owner],[]⟩) (glance j p.env.owner seatSlot)) := by
  have one := go_push (g := g) (st := []) (m := []) (h.byte code 0 0x74 rfl) (by decide) (k := 21) rfl (by decide) seatSlot
    (h.imm code 1 21 _ (seat_imm n).1)
  have two := go_sload (g := g-3) (x := seatSlot) (st := []) (m := []) (h.byte code 22 0x54 rfl) (by decide)
  have code' : (glance j p.env.owner seatSlot).ledger.code p.env.codeAt = R := code
  have start := one.trans two
  change Exact _ _ (put p (g-3-EVM.Storage.sloadCost (j.warmSlot p.env.owner seatSlot)) ⟨23,[seatOf j p.env.owner],[]⟩ _) at start
  generalize j.warmSlot p.env.owner seatSlot = warm at *
  generalize seatOf j p.env.owner = v at *
  generalize glance j p.env.owner seatSlot = k at *
  have rest := start.trans <| (go_dup1 (m := []) (h.byte code' 23 0x80 rfl) (by simp)).trans <|
    (go_push (h.byte code' 24 0x60 rfl) (by simp) (k := 1) rfl (by decide) 160 (h.imm code' 25 1 _ rfl)).trans <|
    (go_shr (h.byte code' 26 0x1c rfl) (by simp)).trans <|
    (go_push (h.byte code' 27 0x60 rfl) (by simp) (k := 1) rfl (by decide) n (h.imm code' 28 1 _ (small_imm n h.small).1)).trans <|
    (go_lt (h.byte code' 29 0x10 rfl) (by simp)).trans <|
    (go_iszero (h.byte code' 30 0x15 rfl) (by simp)).trans <|
    go_push (h.byte code' 31 0x60 rfl) (by simp) (k := 1) rfl (by decide) 116 (h.imm code' 32 1 _ rfl)
  by_cases later : n < v >>> 160
  · rw [ite_eq_left later]
    rw [show EVM.flag (n < v >>> 160) = 1 from ite_eq_left later] at rest
    have all := rest.trans <| (go_stay (h.byte code' 33 0x57 rfl) (by simp)).trans <|
      (go_push0 (h.byte code' 34 0x5f rfl) (by simp)).trans <| go_push0 (h.byte code' 35 0x5f rfl) (by simp)
    exact all.at (by show _ = headPrice warm (n < v >>> 160); unfold headPrice; rw [ite_eq_left later]; omega)
  · rw [ite_eq_right later]
    rw [show EVM.flag (n < v >>> 160) = 0 from ite_eq_right later] at rest
    have all := rest.trans <| go_jump (h.byte code' 33 0x57 rfl) (by simp) (by decide) (h.to code')
    exact all.at (by show _ = headPrice warm (n < v >>> 160); unfold headPrice; rw [ite_eq_right later]; omega)

/-! ### Calls to other code of the same account -/

omit H in
theorem words_idem (n : Nat) : EVM.words (32 * EVM.words n) = EVM.words n := by unfold EVM.words; omega

/-- The price of the call. The memory is there already. -/
def reachFee (j : State) (x : Address) : Nat := if j.warm x then 100 else 2600

/-- What the other code gets of `g` gas behind the price. -/
def granted (g q : Nat) : Nat := min q (g - g/64)

/-- The memory in whole words. -/
def whole (m : Bytes) : Bytes := EVM.slice m 0 (32 * EVM.words m.length)

/-- The frame of the other code. -/
def lent (p : Process) (x : Address) (args : Bytes) (g : Nat) : Frame :=
  {p.env with codeAt := x, data := args, gas := g}

def lentWorld (j : State) (x : Address) : State := {j.touch x with depth := j.depth + 1}

/-- The caller after the answer `a`. -/
def lentBack (p : Process) (j : State) (f : Frame) (pc left : Nat) (st : List Nat) (m : Bytes) (a : Outcome) : Process :=
  put {p with returnData := data a.exit, observations := p.observations ++ ⟨.delegateCall,f,a.exit,a.gasLeft⟩ :: a.observed}
    (left + a.gasLeft) ⟨pc,(if a.exit.success then 1 else 0)::st,m⟩
    {(if a.exit.success then a.pending else j.touch f.codeAt) with depth := j.depth}

/-- The arguments stand at `o`, and nothing is written where the answer could go. -/
theorem delegate_step {a len q o oo : Nat} (b : Byte p j pc 0xf4) (fits : len = 0 ∨ o + len ≤ m.length) :
    let P := put p g ⟨pc,q::a::o::len::oo::0::st,m⟩ j
    let x : Address := Fin.ofNat _ a
    let fee := reachFee j x
    let grant := granted (g-fee) q
    let child := lent p x (EVM.slice (whole m) o len) grant
    (g < fee → step P = .halt .exception 0) ∧
    (fee ≤ g → 1024 ≤ j.depth → step P =
      .next (put {p with returnData := []} (g-fee) ⟨pc+1,0::st,whole m⟩ (j.touch x))) ∧
    (fee ≤ g → j.depth < 1024 → ∃ t, step P = .enter t ∧ t.entry = lentWorld j x ∧ t.child = child ∧
      ∀ r, resume t r = lentBack p j child (pc+1) (g-fee-grant) st (whole m) r) := by
  intro P x fee grant child
  let msg : Message := ⟨.delegateCall,x,q,o,len,oo,0,st⟩
  have size : msg.memorySize m = 32 * EVM.words m.length := by
    unfold Message.memorySize
    have : max m.length (max (endOf msg.inOffset msg.inSize) (endOf msg.outOffset msg.outSize)) = m.length := by
      change max m.length (max (endOf o len) (endOf oo 0)) = _
      unfold endOf
      split <;> simp <;> omega
    rw [this]
  have cost : overhead P msg = fee := by
    unfold overhead
    change EVM.memCost (msg.memorySize m) - EVM.memCost m.length + fee + 0 = fee
    have : EVM.memCost (msg.memorySize m) = EVM.memCost m.length := by
      rw [size]; unfold EVM.memCost; rw [words_idem]
    omega
  have op : opcode P = 0xf4 := opcode_of b
  have begin_ : beginCall P = invoke P msg := by
    unfold beginCall
    change (match parse ((j.ledger.code p.env.codeAt)[pc]?.getD 0) (q::a::o::len::oo::0::st) with
      | .unsupported => _ | .underflow => _ | .call msg => _) = _
    rw [show _ = _ from b]
    rfl
  have act : step P = match invoke P msg with
      | .exception => .halt .exception 0 | .refused q => .next q | .entered t => .enter t | .unsupported => .unsupported := by
    have op' : ((image P)[P.cpu.pc]?.getD 0).toNat = 0xf4 := op
    rw [step,EVM.Storage.step,EVM.step]
    dsimp only
    rw [op']
    change extra P = _
    rw [extra]
    dsimp only
    rw [op',begin_] <;> rfl
  have mem : EVM.slice m 0 (msg.memorySize m) = whole m := by rw [size]; rfl
  let paused : Process := ⟨{p.env with gas := g-fee-grant},⟨pc+1,st,whole m⟩,j.touch x,[],p.observations⟩
  have go : invoke P msg = if g < fee then .exception else
      if j.depth + 1 > 1024 ∨ j.ledger.balance p.env.owner < 0 then
        .refused (finishCall ⟨paused,msg,child⟩ ⟨j.touch x,.refused,grant,[]⟩)
      else .entered ⟨paused,msg,child⟩ := by
    have routed : P.env.child msg.kind msg.target
        (EVM.slice (EVM.slice P.cpu.memory 0 (msg.memorySize P.cpu.memory)) msg.inOffset msg.inSize)
        (forwarded (P.env.gas - fee) msg.requested + stipend msg) = some child := by
      rw [show EVM.slice P.cpu.memory 0 (msg.memorySize P.cpu.memory) = whole m from mem]
      rfl
    unfold invoke
    dsimp only
    rw [cost,routed,show EVM.slice P.cpu.memory 0 (msg.memorySize P.cpu.memory) = whole m from mem]
    rfl
  rw [act,go]
  refine ⟨fun low => ?_,fun paid deep => ?_,fun paid shallow => ?_⟩
  · rw [ite_eq_left low]
  · rw [ite_eq_right (Nat.not_lt.mpr paid),ite_eq_left (.inl (by omega))]
    have back : g - fee - grant + grant = g - fee := by
      have : grant ≤ g - fee := Nat.le_trans (Nat.min_le_right _ _) (Nat.sub_le _ _)
      omega
    show Action.next _ = _
    unfold finishCall put
    simp [data,Exit.success,Attempt.finish,EVM.put]
    exact ⟨⟨rfl,rfl,rfl,rfl,rfl,back,rfl⟩,⟨rfl,rfl,rfl⟩,rfl,rfl⟩
  · rw [ite_eq_right (Nat.not_lt.mpr paid),ite_eq_right (by omega)]
    refine ⟨_,rfl,?_,rfl,fun o => ?_⟩
    · show ({(j.touch x) with ledger := j.ledger.transfer p.env.owner x 0, depth := j.depth + 1} : State) = _
      rw [show j.ledger.transfer p.env.owner x 0 = j.ledger from ite_eq_left (.inl rfl)]
      rfl
    · unfold resume finishCall lentBack put
      simp only [EVM.put]
      rfl

/-! ### Memory around the call -/

omit H in
theorem slice_whole (m : Bytes) {o k : Nat} (fits : k = 0 ∨ o + k ≤ m.length) : EVM.slice (whole m) o k = EVM.slice m o k := by
  rcases fits with rfl | fits
  · simp [EVM.slice]
  have le : m.length ≤ 32 * EVM.words m.length := by unfold EVM.words; omega
  unfold whole EVM.slice
  dsimp only
  rw [List.drop_zero,List.take_of_length_le le,List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by rw [List.length_drop]; omega)]

omit H in
theorem slice_self (m : Bytes) : EVM.slice m 0 m.length = m := by simp [EVM.slice]

omit H in
theorem put_front (m d : Bytes) : EVM.slice (EVM.put m 0 d) 0 d.length = d ∧ d.length ≤ (EVM.put m 0 d).length := by
  cases d with
  | nil => exact ⟨by simp [EVM.slice],Nat.zero_le _⟩
  | cons b d =>
    have : EVM.put m 0 (b::d) = (b::d) ++ m.drop (0 + (b::d).length) := by
      unfold EVM.put EVM.slice; simp
    rw [this]
    constructor
    · unfold EVM.slice
      rw [List.drop_zero,List.take_left]
      simp
    · rw [List.length_append]; omega

omit H in
theorem expand_none {off n : Nat} (fits : n = 0 ∨ off + n ≤ m.length) : EVM.expand m off n = 0 := by
  unfold EVM.expand
  split
  · rfl
  · have : EVM.words (off+n) ≤ EVM.words m.length := by unfold EVM.words; omega
    have : EVM.memCost (off+n) ≤ EVM.memCost m.length := by
      unfold EVM.memCost
      exact Nat.add_le_add (Nat.mul_le_mul_left 3 this) (Nat.div_le_div_right (Nat.pow_le_pow_left this 2))
    omega

/-- RETURN and REVERT of bytes that lie in memory. -/
theorem ends_with {off n : Nat} {b : UInt8} (b' : Byte p j pc b) (which : b = 0xf3 ∨ b = 0xfd) (fits : n = 0 ∨ off + n ≤ m.length) :
    step (put p g ⟨pc,off::n::st,m⟩ j) =
      .halt (if b = 0xf3 then .returned (EVM.slice m off n) else .reverted (EVM.slice m off n)) g := by
  have h : EVM.step (j.ledger.code p.env.codeAt) ⟨p.env.data,p.env.value⟩ ⟨pc,off::n::st,m⟩ =
      .halt 0 (b == 0xfd) (EVM.slice m off n) := by
    unfold EVM.step
    dsimp only
    rw [show _ = _ from b']
    rcases which with rfl | rfl
    · change EVM.Action.halt (EVM.expand m off n) false _ = _; rw [expand_none fits]; rfl
    · change EVM.Action.halt (EVM.expand m off n) true _ = _; rw [expand_none fits]; rfl
  unfold step EVM.Storage.step
  change (match (match EVM.step (j.ledger.code p.env.codeAt) ⟨p.env.data,p.env.value⟩ ⟨pc,off::n::st,m⟩ with
    | .next g b => EVM.Storage.Action.next g 0 b (project j p.env.owner) | .halt g r d => .halt g r d
    | .exception => .exception
    | .unsupported => EVM.Storage.extra _ _ _ _) with
    | .next cost guard b s => advance _ cost guard b _
    | .halt cost reverted data => if g < cost then .halt .exception 0
        else .halt (if reverted then .reverted data else .returned data) (g-cost)
    | .exception => .halt .exception 0 | .unsupported => _) = _
  rw [h]
  dsimp only
  rw [ite_eq_right (Nat.not_lt_zero _)]
  rcases which with rfl | rfl <;> rfl

/-! ### Handing a call on -/

/-- What it costs to move `n` bytes to the start of the memory. -/
def moving (n : Nat) : Nat := 3 + 3*EVM.words n + EVM.memCost n

/-- The whole input is in memory when the other code is called. -/
theorem forward_goes (h : Fronted R n) (code : j.ledger.code p.env.codeAt = R) (W : Nat) :
    ∃ g', Goes (moving p.env.data.length + 18) (put p g ⟨36,[0,0,W],[]⟩ j)
      (put p g' ⟨44,[g',W,0,p.env.data.length,0,0,W],p.env.data⟩ j) := by
  have a := (go_size (g := g) (st := [0,0,W]) (m := []) (h.byte code 36 0x36 rfl) (by simp)).trans <|
    (go_push0 (h.byte code 37 0x5f rfl) (by simp)).trans <| go_push0 (h.byte code 38 0x5f rfl) (by simp)
  obtain ⟨g₁,b⟩ := go_input (p := p) (j := j) (g := g-2-2-2) (st := [0,0,W]) (m := []) (dst := 0) (off := 0)
    (n := p.env.data.length) (h.byte code 39 0x37 rfl) (by simp)
  rw [slice_self,show EVM.put [] 0 p.env.data = p.env.data by unfold EVM.put EVM.slice; split <;> simp_all] at b
  have c := (go_size (g := g₁) (st := [0,0,W]) (m := p.env.data) (h.byte code 40 0x36 rfl) (by simp)).trans <|
    (go_push0 (h.byte code 41 0x5f rfl) (by simp)).trans <| (go_dup5 (h.byte code 42 0x84 rfl) (by simp)).trans <|
    go_gas (h.byte code 43 0x5a rfl) (by simp)
  refine ⟨_,(a.goes.trans (b.trans c.goes)).more ?_⟩
  unfold moving
  rw [Nat.zero_add]
  omega

/-- The answer of the other code is the answer of this one. -/
theorem forward_ends (h : Fronted R n) (code : j.ledger.code p.env.codeAt = R) (W ok : Nat) (bit : ok = 0 ∨ ok = 1) :
    ∃ q left, Goes (moving p.returnData.length + 32) (put p g ⟨45,[ok,W],m⟩ j) q ∧ q.journal = j ∧
      step q = .halt (if ok = 1 then .returned p.returnData else .reverted p.returnData) left := by
  have a := (go_answer (g := g) (st := [ok,W]) (m := m) (h.byte code 45 0x3d rfl) (by simp)).trans <|
    (go_push0 (h.byte code 46 0x5f rfl) (by simp)).trans <| go_push0 (h.byte code 47 0x5f rfl) (by simp)
  obtain ⟨g₁,b⟩ := go_fetch (p := p) (j := j) (g := g-2-2-2) (st := [ok,W]) (m := m) (dst := 0) (off := 0)
    (n := p.returnData.length) (h.byte code 48 0x3e rfl) (by simp) (by omega)
  rw [slice_self] at b
  obtain ⟨there,fits⟩ := put_front m p.returnData
  generalize EVM.put m 0 p.returnData = M at *
  have c := (go_push0 (g := g₁) (st := [ok,W]) (m := M) (h.byte code 49 0x5f rfl) (by simp)).trans <|
    (go_answer (h.byte code 50 0x3d rfl) (by simp)).trans <| (go_swap2 (h.byte code 51 0x91 rfl) (by simp)).trans <|
    go_push (h.byte code 52 0x60 rfl) (by simp) (k := 1) rfl (by decide) 56 (h.imm code 53 1 _ rfl)
  have start := a.goes.trans (b.trans c.goes)
  rcases bit with rfl | rfl
  · have last := ends_with (p := p) (j := j) (g := g₁-2-2-3-3-10) (off := 0) (n := p.returnData.length) (st := [W]) (m := M)
      (h.byte code 55 0xfd rfl) (.inr rfl) (by omega)
    rw [there] at last
    refine ⟨_,_,(start.trans (go_stay (h.byte code 54 0x57 rfl) (by simp)).goes).more ?_,rfl,last⟩
    unfold moving; rw [Nat.zero_add]; omega
  · have last := ends_with (p := p) (j := j) (g := g₁-2-2-3-3-10-1) (off := 0) (n := p.returnData.length) (st := [W]) (m := M)
      (h.byte code 57 0xf3 rfl) (.inl rfl) (by omega)
    rw [there] at last
    refine ⟨_,_,(start.trans ((go_jump (h.byte code 54 0x57 rfl) (by simp) (by decide) (h.to code)).trans
      (go_dest (h.byte code 56 0x5b rfl) (by simp))).goes).more ?_,rfl,last⟩
    unfold moving; rw [Nat.zero_add]; omega

/-! ### Handing the upgrade over -/

theorem ends_stop (b : Byte p j pc 0) : step (put p g ⟨pc,st,m⟩ j) = .halt (.returned []) g := by
  have h : EVM.step (j.ledger.code p.env.codeAt) ⟨p.env.data,p.env.value⟩ ⟨pc,st,m⟩ = .halt 0 false [] := by
    unfold EVM.step
    dsimp only
    rw [show _ = _ from b]
    rfl
  unfold step EVM.Storage.step
  change (match (match EVM.step (j.ledger.code p.env.codeAt) ⟨p.env.data,p.env.value⟩ ⟨pc,st,m⟩ with
    | .next g b => EVM.Storage.Action.next g 0 b (project j p.env.owner) | .halt g r d => .halt g r d
    | .exception => .exception
    | .unsupported => EVM.Storage.extra _ _ _ _) with
    | .next cost guard b s => advance _ cost guard b _
    | .halt cost reverted data => if g < cost then .halt .exception 0
        else .halt (if reverted then .reverted data else .returned data) (g-cost)
    | .exception => .halt .exception 0 | .unsupported => _) = _
  rw [h]
  exact ite_eq_right (Nat.not_lt_zero _)

/-- The call that upgrades, as the next code will see it. -/
def handed (data : Bytes) : Bytes := EVM.slice data 0 36

/-- The first argument of the call. -/
def nextWord (data : Bytes) : Nat := EVM.read 32 (data.drop 4)

/-- The method that upgrades has done its part. The same call goes to the code that the caller has named. -/
theorem handover_goes (h : Fronted R n) (code : j.ledger.code p.env.codeAt = R) (w : st.length + 8 ≤ 1024) :
    ∃ g' M, Goes 39 (put p g ⟨59,st,m⟩ j) (put p g' ⟨73,g'::nextWord p.env.data::0::36::0::0::st,M⟩ j) ∧
      36 ≤ M.length ∧ EVM.slice M 0 36 = handed p.env.data := by
  have a := (go_push0 (g := g) (st := st) (m := m) (h.byte code 59 0x5f rfl) (by omega)).trans <|
    (go_push0 (h.byte code 60 0x5f rfl) (by simp; omega)).trans <|
    (go_push (h.byte code 61 0x60 rfl) (by simp; omega) (k := 1) rfl (by decide) 36 (h.imm code 62 1 _ rfl)).trans <|
    (go_push0 (h.byte code 63 0x5f rfl) (by simp; omega)).trans <|
    (go_push (h.byte code 64 0x60 rfl) (by simp; omega) (k := 1) rfl (by decide) 36 (h.imm code 65 1 _ rfl)).trans <|
    (go_push0 (h.byte code 66 0x5f rfl) (by simp; omega)).trans <| go_push0 (h.byte code 67 0x5f rfl) (by simp; omega)
  obtain ⟨g₁,b⟩ := go_input (p := p) (j := j) (g := g-2-2-3-2-3-2-2) (st := 0::36::0::0::st) (m := m) (dst := 0) (off := 0)
    (n := 36) (h.byte code 68 0x37 rfl) (by simp; omega)
  have size : (EVM.slice p.env.data 0 36).length = 36 := by unfold EVM.slice; simp; omega
  obtain ⟨there,fits⟩ := put_front m (EVM.slice p.env.data 0 36)
  rw [size] at there fits
  generalize EVM.put m 0 (EVM.slice p.env.data 0 36) = M at *
  have c := (go_push (g := g₁) (st := 0::36::0::0::st) (m := M) (h.byte code 69 0x60 rfl) (by simp; omega) (k := 1) rfl
      (by decide) 4 (h.imm code 70 1 _ rfl)).trans <|
    (go_word (h.byte code 71 0x35 rfl) (by simp; omega)).trans <| go_gas (h.byte code 72 0x5a rfl) (by simp; omega)
  exact ⟨_,M,(a.goes.trans (b.trans c.goes)).more (by decide),fits,there⟩

/-- The upgrade holds if the other code succeeded and a later version runs now. Otherwise the call fails with its answer. -/
theorem handover_ends (h : Fronted R n) (code : j.ledger.code p.env.codeAt = R) (w : st.length + 8 ≤ 1024) (ok : Nat)
    (bit : ok = 0 ∨ ok = 1) : ∃ q left, Goes (moving p.returnData.length + 2160) (put p g ⟨74,ok::st,m⟩ j) q ∧
      q.journal = glance j p.env.owner seatSlot ∧ step q = .halt (if ok = 1 ∧ n < seatOf j p.env.owner >>> 160 then .returned []
        else .reverted p.returnData) left := by
  have one := go_push (g := g) (st := ok::st) (m := m) (h.byte code 74 0x74 rfl) (by simp; omega) (k := 21) rfl (by decide) seatSlot
    (h.imm code 75 21 _ (seat_imm n).2)
  have two := go_sload (g := g-3) (x := seatSlot) (st := ok::st) (m := m) (h.byte code 96 0x54 rfl) (by simp; omega)
  have code' : (glance j p.env.owner seatSlot).ledger.code p.env.codeAt = R := code
  have paid : EVM.Storage.sloadCost (j.warmSlot p.env.owner seatSlot) ≤ 2100 := by
    unfold EVM.Storage.sloadCost; split <;> decide
  have start := one.trans two
  generalize EVM.Storage.sloadCost _ = cold at start paid
  generalize g-3-cold = g₂ at start
  change Exact _ _ (put p g₂ ⟨97,seatOf j p.env.owner::ok::st,m⟩ _) at start
  generalize seatOf j p.env.owner = v at *
  generalize glance j p.env.owner seatSlot = k at *
  have rest := start.trans <|
    (go_push (h.byte code' 97 0x60 rfl) (by simp; omega) (k := 1) rfl (by decide) 160 (h.imm code' 98 1 _ rfl)).trans <|
    (go_shr (h.byte code' 99 0x1c rfl) (by simp; omega)).trans <|
    (go_push (h.byte code' 100 0x60 rfl) (by simp; omega) (k := 1) rfl (by decide) n (h.imm code' 101 1 _ (small_imm n h.small).2)).trans <|
    (go_lt (h.byte code' 102 0x10 rfl) (by simp; omega)).trans <|
    (go_and (h.byte code' 103 0x16 rfl) (by omega)).trans <|
    go_push (h.byte code' 104 0x60 rfl) (by simp; omega) (k := 1) rfl (by decide) 114 (h.imm code' 105 1 _ rfl)
  have both : EVM.flag (n < v >>> 160) &&& ok = if ok = 1 ∧ n < v >>> 160 then 1 else 0 := by
    unfold EVM.flag
    rcases bit with rfl | rfl <;> split <;> simp_all
  rw [both] at rest
  split at rest
  · next good =>
    have last := ends_stop (p := p) (j := k) (g := g₂-3-3-3-3-3-3-10-1) (st := st) (m := m) (h.byte code' 115 0 rfl)
    rw [ite_eq_left good]
    refine ⟨_,_,(rest.trans <| (go_jump (h.byte code' 106 0x57 rfl) (by omega) (by decide) (h.to code')).trans <|
      go_dest (h.byte code' 114 0x5b rfl) (by omega)).goes.more ?_,rfl,last⟩
    unfold moving; omega
  · next bad =>
    have a := (go_stay (g := g₂-3-3-3-3-3-3) (x := 114) (st := st) (m := m) (h.byte code' 106 0x57 rfl) (by omega)).trans <|
      (go_answer (h.byte code' 107 0x3d rfl) (by omega)).trans <|
      (go_push0 (h.byte code' 108 0x5f rfl) (by simp; omega)).trans <| go_push0 (h.byte code' 109 0x5f rfl) (by simp; omega)
    obtain ⟨g₁,b⟩ := go_fetch (p := p) (j := k) (g := g₂-3-3-3-3-3-3-10-2-2-2) (st := st) (m := m) (dst := 0) (off := 0)
      (n := p.returnData.length) (h.byte code' 110 0x3e rfl) (by omega) (by omega)
    rw [slice_self] at b
    obtain ⟨there,fits⟩ := put_front m p.returnData
    generalize EVM.put m 0 p.returnData = M at *
    have c := (go_answer (g := g₁) (st := st) (m := M) (h.byte code' 111 0x3d rfl) (by omega)).trans <|
      go_push0 (h.byte code' 112 0x5f rfl) (by simp; omega)
    have last := ends_with (p := p) (j := k) (g := g₁-2-2) (off := 0) (n := p.returnData.length) (st := st) (m := M)
      (h.byte code' 113 0xfd rfl) (.inr rfl) (by omega)
    rw [there] at last
    rw [ite_eq_right bad]
    refine ⟨_,_,(rest.goes.trans (a.goes.trans (b.trans c.goes))).more ?_,rfl,last⟩
    unfold moving; rw [Nat.zero_add]; omega

end Hence.Core.Sound

import Hence.Core.Exec.Check
import Hence.Core.Sound.Creation

/-! The creation of a package reduced to one condition per path.

The initcode is followed like a runtime. Its arguments stand behind it, so a
condition speaks about words of the code. Whether the returned bytes are the
runtime is computed. -/
namespace Hence.Core
open EVM (Bytes Hash modulus read write)
open World hiding Bytes
open World.Execution Storage Sound

namespace Abi
open EVM
open Spec (Wire Slot flat accepts)

theorem split_succ (w n : Nat) (data : Bytes) :
    split w (n+1) data = read w data :: split w n (data.drop w) := by
  unfold split
  rw [List.range_succ_eq_map,List.map_cons,List.map_map,Nat.mul_zero,List.drop_zero]
  refine congrArg _ (List.map_congr_left fun i _ => ?_)
  change read w (data.drop (w*(i+1))) = read w ((data.drop w).drop (w*i))
  rw [List.drop_drop,Nat.mul_succ,Nat.add_comm]

theorem read_front (n v : Nat) (rest : Bytes) : read n (write n v ++ rest) = v % 256^n := by
  rw [Exec.read_append n _ _ (Nat.le_of_eq (write_length n v).symm),read_write]

theorem write_split (m n v : Nat) : write (m+n) v = write m (v / 256^n) ++ write n v := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    rw [Nat.succ_add,write,write,List.cons_append,ih,Nat.div_div_eq_div_mul,← Nat.pow_add,
      Nat.add_comm n m]

theorem carried {w : Wire} {v : Nat} (ok : Abi.fits w = true) (h : w.carries v = true) :
    if w = .pair then v < 2^512 else Wire.word w v < 2^256 ∧ Wire.value w (Wire.word w v) = v := by
  have pow {a : Nat} (x : v < 2^a) (h : a ≤ 256) : v < 2^256 ∧ v = v :=
    ⟨Nat.lt_of_lt_of_le x (Nat.pow_le_pow_right (by decide) h),rfl⟩
  cases w with
  | uint bits => exact pow (of_decide_eq_true h) (of_decide_eq_true ok)
  | int bits =>
    have : bits ≤ 256 := of_decide_eq_true ok
    exact pow (of_decide_eq_true h) (by omega)
  | address => exact pow (of_decide_eq_true h) (by decide)
  | bool => exact pow (a := 1) (of_decide_eq_true h) (by decide)
  | ack => exact pow (a := 1) (of_decide_eq_true h) (by decide)
  | bytes32 => exact ⟨of_decide_eq_true h,rfl⟩
  | bytes count =>
    have small : v < 2^(8*count) := of_decide_eq_true h
    have most : count ≤ 32 := of_decide_eq_true ok
    have pos : 0 < 2^(8*(32-count)) := Nat.pow_pos (by decide)
    refine ⟨?_,?_⟩
    · refine Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right small pos) ?_
      rw [← Nat.pow_add]; congr 1; omega
    · change (if v * 2^(8*(32-count)) % 2^(8*(32-count)) = 0 then v * 2^(8*(32-count)) / 2^(8*(32-count)) else modulus) = v
      rw [ite_eq_left (Nat.mul_mod_left _ _),Nat.mul_div_cancel _ pos]
  | pair => exact of_decide_eq_true h
  | string => cases ok

/-- What `received` can read: a string, or a value that fits its words. -/
def Slot.fits (s : Slot) : Bool := s.wire matches .string || Abi.fits s.wire

private theorem word_mod {v n : Nat} (h : v < 2^256) (e : 256^n = 2^256) : v % 256^n = v := by
  rw [e]; exact Nat.mod_eq_of_lt h

private theorem front (w v n : Nat) (rest : Bytes) :
    split w (n+1) (write w v ++ rest) = v % 256^w :: split w n rest := by
  rw [split_succ,read_front]
  congr 2
  have := List.drop_left (l₁ := write w v) (l₂ := rest)
  rwa [write_length] at this

set_option exponentiation.threshold 600 in
private theorem halves {v : Nat} (h : v < 2^512) :
    v / 256^32 % 256^32 * modulus + v % 256^32 = v := by
  have e : (256:Nat)^32 = modulus := by decide
  have low : v / modulus < modulus := by
    refine Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq h ?_)
    decide
  rw [e,Nat.mod_eq_of_lt low]
  exact Nat.div_add_mod' v modulus

/-- Words come back if every value fits its own. -/
theorem values_written (ss : List Slot) (vs : List Nat) (rest : Bytes) (len : ss.length = vs.length)
    (h : ∀ x ∈ ss.zip vs, if x.1.wire = .pair then x.2 < 2^512 else
      Wire.word x.1.wire x.2 < 2^256 ∧ Wire.value x.1.wire (Wire.word x.1.wire x.2) = x.2) :
    values ss (split 32 ((ss.map fun s => Wire.words s.wire).sum)
      (((ss.zip vs).flatMap fun (s,v) => write (32 * Wire.words s.wire) (Wire.word s.wire v)) ++ rest)) = vs := by
  have e : (256:Nat)^32 = 2^256 := by rw [show 256 = 2^8 from rfl,← Nat.pow_mul]
  induction ss generalizing vs with
  | nil => cases vs with | nil => rfl | cons _ _ => cases len
  | cons s ss ih =>
    cases vs with
    | nil => cases len
    | cons v vs =>
      have tail := ih vs (Nat.succ.inj len) fun x m => h x (by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ m)
      have bound := h (s,v) (by rw [List.zip_cons_cons]; exact List.mem_cons_self)
      dsimp only at bound
      rw [List.zip_cons_cons,List.flatMap_cons,List.append_assoc,List.map_cons,List.sum_cons]
      dsimp only
      by_cases pair : s.wire = .pair
      · rw [ite_eq_left pair] at bound
        have words : Wire.words s.wire = 1+1 := by rw [pair]; rfl
        rw [words,show Wire.word s.wire v = v by rw [pair]; rfl,Nat.mul_succ,Nat.mul_one,write_split,List.append_assoc,
          Nat.add_comm (1+1),← Nat.add_assoc,front,front]
        unfold values
        rw [pair]
        dsimp only
        rw [tail,halves bound]
      · rw [ite_eq_right pair] at bound
        have words : Wire.words s.wire = 1 := by
          unfold Wire.words; split
          · next x => exact absurd x pair
          · rfl
        rw [words,Nat.mul_one,Nat.add_comm 1,front,word_mod bound.1 e]
        unfold values
        split
        · next x _ => exact absurd x pair
        · rw [tail,bound.2]

/-- Encoded values come back. -/
theorem values_encoded (ss : List Slot) (vs : List Nat) (rest : Bytes)
    (ok : ∀ s ∈ ss, fits s.wire = true) (len : ss.length = vs.length)
    (h : ((ss.zip vs).all fun (s,n) => s.accepts n) = true) :
    values ss (split 32 ((ss.map fun s => Wire.words s.wire).sum)
      (((ss.zip vs).flatMap fun (s,v) => write (32 * Wire.words s.wire) (Wire.word s.wire v)) ++ rest)) = vs := by
  refine values_written ss vs rest len fun (s,v) m => ?_
  have here := List.all_eq_true.mp h _ m
  simp only [Slot.accepts,Bool.and_eq_true] at here
  exact carried (ok s (List.of_mem_zip m).1) here.2

/-- The words of the head fit, those that point to a string included. -/
theorem fronts_fit (xs : List (Slot × Nat)) (next : Nat) (ok : ∀ x ∈ xs, Slot.fits x.1 = true ∧ x.1.accepts x.2 = true)
    (small : next + (xs.flatMap fun (s,v) => tail s v).length < 2^64) :
    ∀ x ∈ (xs.map (·.1)).zip (fronts next xs), if x.1.wire = .pair then x.2 < 2^512 else
      Wire.word x.1.wire x.2 < 2^256 ∧ Wire.value x.1.wire (Wire.word x.1.wire x.2) = x.2 := by
  induction xs generalizing next with
  | nil => nofun
  | cons x xs ih =>
    obtain ⟨s,v⟩ := x
    rw [List.flatMap_cons,List.length_append,← Nat.add_assoc] at small
    intro y m
    rw [List.map_cons,fronts,List.zip_cons_cons] at m
    rcases List.mem_cons.mp m with rfl | m
    · have ⟨fit,ok⟩ := ok (s,v) List.mem_cons_self
      dsimp only at fit ok ⊢
      by_cases text : s.wire = .string
      · rw [text]
        exact ⟨Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) small)
          (show 2^64 < 2^256 by decide),rfl⟩
      · unfold Slot.fits at fit
        simp only [Slot.accepts,Bool.and_eq_true] at ok
        have here := carried (w := s.wire) (v := v)
          (by cases e : s.wire <;> first | (rw [e] at fit; exact fit) | exact absurd e text) ok.2
        have same : (match s.wire with | .string => next | _ => v) = v := by
          split
          · next e => exact absurd e text
          · rfl
        exact Eq.mpr (congrArg (fun n => if s.wire = .pair then n < 2^512 else
          Wire.word s.wire n < 2^256 ∧ Wire.value s.wire (Wire.word s.wire n) = n) same) here
    · exact ih _ (fun x m => ok x (List.mem_cons_of_mem _ m)) small y m

/-- Decoding gives back the arguments, strings included. -/
theorem received_encoded {slots : List Slot} {args : List Nat} (fit : (flat slots).all Slot.fits = true)
    (typed : accepts slots args = true) (small : (encode slots args).length < 2^64) :
    lies slots (encode slots args) (split 32 (words slots) (encode slots args)) = true ∧
      received slots (encode slots args) (split 32 (words slots) (encode slots args)) = args := by
  unfold accepts at typed
  rw [Bool.and_eq_true,beq_iff_eq] at typed
  have one : ((flat slots).zip args).map (·.1) = flat slots := List.map_fst_zip (Nat.le_of_eq typed.1)
  have two : ((flat slots).zip args).map (·.2) = args := List.map_snd_zip (Nat.le_of_eq typed.1.symm)
  have sum : (((flat slots).zip args).map fun (s,_) => Wire.words s.wire).sum = words slots := by
    rw [zip_words typed.1]; rfl
  have good : ∀ x ∈ (flat slots).zip args, Slot.fits x.1 = true ∧ x.1.accepts x.2 = true := fun x m =>
    ⟨List.all_eq_true.mp fit _ (List.of_mem_zip m).1,List.all_eq_true.mp typed.2 x m⟩
  unfold lies received
  unfold encode layout at small ⊢
  rw [sum] at small ⊢
  generalize (flat slots).zip args = xs at *
  have long : (heads (32*words slots) xs).length = 32*words slots := by rw [heads_length,sum]
  have back := tails_back xs (heads (32*words slots) xs) small
  rw [List.length_append,long] at small
  have front := values_written (xs.map (·.1)) (fronts (32*words slots) xs) (xs.flatMap fun (s,v) => tail s v)
    (by rw [List.length_map,fronts_length]) (fronts_fit xs _ good small)
  rw [← heads_fronts,List.map_map] at front
  rw [show (List.map ((fun s => Wire.words s.wire) ∘ fun x => x.1) xs).sum = words slots from sum] at front
  rw [long,one,two] at back
  rw [one] at front
  rw [front]
  exact back

/-- So the usual creation code does what the specification says for its arguments. -/
theorem create_encoded {p : Core.Spec} (fit : (flat p.creation.inputs).all Slot.fits = true)
    (taken : p.creation.inputs.all Slot.taken = true) (small : size p.creation.inputs < 2^64) {args : List Nat}
    (typed : accepts p.creation.inputs args = true) (c : Spec.Ctx) :
    create p c (encode p.creation.inputs args) = p.create c args := by
  have same : (flat p.creation.inputs).length = args.length := by
    have typed := typed
    unfold accepts at typed
    rw [Bool.and_eq_true,beq_iff_eq] at typed
    exact typed.1
  have length := encode_length same
  have long : (encode p.creation.inputs args).length < 2^64 := by
    rw [length]; exact Nat.lt_of_le_of_lt (extent_le taken typed) small
  have ⟨inside,back⟩ := received_encoded fit typed long
  have enough : 32*words p.creation.inputs ≤ (encode p.creation.inputs args).length := by
    rw [length]; exact Nat.le_add_right _ _
  unfold create
  dsimp only
  rw [inside,back,trim_accepts typed]
  exact ite_eq_right fun h => h.elim (fun h => Nat.not_lt_of_le enough h.1) nofun

end Abi

namespace Exec

/-- The head of the arguments that an initcode of length `n` finds behind itself. -/
def behind (P : Package) (n : Nat) (σ : Val) : List Nat :=
  (List.range (Abi.words P.spec.creation.inputs)).map fun i => read 32 ((σ.buf .code).drop (n+32*i))

/-- These arguments. -/
def supplied (P : Package) (n : Nat) (σ : Val) : List Nat :=
  Abi.trim P.spec.decoding P.spec.creation.inputs (Abi.received P.spec.creation.inputs ((σ.buf .code).drop n) (behind P n σ))

/-- The least bytes behind the initcode, see `least`. -/
def ample (P : Package) : Nat := if P.spec.decoding.created then 0 else 32*Abi.words P.spec.creation.inputs

/-- The bytes behind the initcode are too few for the arguments, or a string does not lie inside of them. -/
def Scant (P : Package) (n : Nat) (σ : Val) : Prop :=
  (σ.buf .code).length < n + ample P ∨
    Abi.lies P.spec.creation.inputs ((σ.buf .code).drop n) (behind P n σ) = false

instance (P : Package) (n : Nat) (σ : Val) : Decidable (Scant P n σ) := inferInstanceAs (Decidable (_ ∨ _))

/-- What the prover owes for one path of the initcode. -/
def Leaf.Founds (P : Package) (n : Nat) (l : Leaf) (rows : List Row) [Hash] (σ : Val) : Prop :=
  let flow := P.spec.create (ctx σ.base σ.frame) (supplied P n σ)
  match l.kind with
  | .fault => False
  | .reverted => (Scant P n σ ∧ l.data.den σ = []) ∨
      (¬ Scant P n σ ∧ ∃ why, flow.Fails why ∧ .reverted (l.data.den σ) = Abi.exit P.spec why)
  | .returned => ¬ Scant P n σ ∧ ∃ r, flow = .done r ∧
      l.state.logs.reverse.map (SLog.den σ) = r.logs.map (Abi.log P.spec σ.frame.owner.val) ∧
      Wrote P σ rows Spec.State.empty r.state ∧ P.spec.Backs r.state (σ.base.ledger.balance σ.frame.owner)

/-- `n` is the length of the initcode without arguments. -/
def Founding (P : Package) (n : Nat) (l : Leaf) : Basis → Prop
  | .closed | .barred _ | .fitted .. => False
  | .void => l.Void
  | .table L => ∀ [Hash] (σ : Val), σ.WF → l.state.holds σ → L.Holds σ Spec.State.empty →
    σ.frame.readOnly = false → n ≤ (σ.buf .code).length → P.Ticks σ.base.ledger.state.timestamp.val →
    l.Founds P n L.writes σ

/-- The bytes of this piece of memory, as far as the initcode tells them. -/
def Chunk.known (init : Bytes) (c : Chunk) : List (Option UInt8) :=
  match c.src with
  | .buf .code => if c.off+c.len ≤ init.length then ((init.drop c.off).take c.len).map some else .replicate c.len none
  | .word (.lit v) => (EVM.slice (write 32 v) c.off c.len).map some
  | .zero => .replicate c.len (some 0)
  | _ => .replicate c.len none

/-- The leaf returns the runtime. Only in the holes there may be other bytes. -/
def Leaf.carries (P : Package) (init : Bytes) (l : Leaf) : Bool :=
  match l.data with
  | .whole _ => false
  | .parts m =>
  let known := m.flatMap (Chunk.known init)
  known.length == P.runtime.length && (known.zip P.runtime).zipIdx.all fun ((k,b),i) =>
    k == some b || P.holes.any fun h => h.start ≤ i && i < h.start+h.bytes

/-- What the leaf puts into this hole. A narrow hole has the last bytes of a word. This is the word itself if the path knows
that the others are zero, so the same field in a hole of 32 bytes has the same value. -/
def Leaf.fills (l : Leaf) (h : Hole) : Option W :=
  match l.data with
  | .parts m =>
    let m := m.slice h.start h.bytes
    if h.bytes = 32 then m.toWord else m.number.map (W.unmask l.state.path)
  | .whole _ => none

/-- The fields in the code, like writes to the storage. -/
def Leaf.graves (P : Package) (l : Leaf) : List Row :=
  P.holes.filterMap fun h => (l.fills h).map fun w => ⟨h.field,h.keys.map .lit,w,h.part⟩

/-- Every hole holds a number, and holes of the same entry hold the same one. -/
def Leaf.agrees (P : Package) (l : Leaf) : Bool :=
  P.holes.all fun h => (l.fills h).isSome && P.holes.all fun g =>
    h.field != g.field || h.keys != g.keys || h.part != g.part || l.fills h == l.fills g

/-- What a path of the initcode writes, to the storage and to the code. -/
def Leaf.laid (P : Package) (l : Leaf) : Except String Lowered :=
  (l.lower P true).map fun L => {L with writes := L.writes ++ l.graves P}

def Leaf.lays (P : Package) (l : Leaf) (L : Lowered) : Bool :=
  match l.laid P with | .ok K => decide (K = L) | .error _ => false

/-- A field in the code has no place in the storage, and it is no word of a long string. -/
def _root_.Hence.Core.Package.codeOnly (P : Package) : Bool :=
  P.holes.all fun h => decide (0 < h.start) && decide (h.bytes ≤ 32 ∧ ∀ k ∈ h.keys, k < modulus) &&
    (P.places.all fun x => x.1 != h.field) && h.part != .long

end Exec

open Exec in
/-- Everything about a creation that is computed. -/
def Package.checkInit (P : Package) (init : Bytes) (n need fuel : Nat) (part : Part) : Bool :=
  decide (init.length = n) && P.sane && (Spec.flat P.spec.creation.inputs).all Abi.Slot.fits &&
  decide (init.length + Abi.size P.spec.creation.inputs ≤ 49152) &&
  EVM.Deployment.validCode P.runtime && P.codeOnly &&
  (match exec (Code.ofBytes init) fuel (birthRoute n).start with
    | .ok ls => decide (ls = part.map (·.1))
    | .error _ => false) &&
  part.all fun (l,b) => l.plain && (l.owed.isNone && l.state.sent.isEmpty) && decide (l.state.need ≤ need) &&
    decide (l.state.cost + EVM.Deployment.deposit P.runtime ≤ need) &&
    (match b with | .table L => l.lays P L | .closed | .void | .barred _ | .fitted .. => true) &&
    (l.kind != .returned || (l.carries P init && l.agrees P))

namespace Exec
variable [H : Hash] {P : Package} {init : Bytes} {l : Leaf} {σ : Val} {o : Order}

theorem Leaf.Presumes.code (h : l.Presumes P init σ o) : σ.buf .code = P.initcode init o := by
  unfold Val.buf
  rw [h.base,h.frame]
  exact ite_eq_left rfl

/-- The specification decodes the bytes that the code finds behind the initcode. -/
theorem Leaf.Presumes.flow (h : l.Presumes P init σ o) (c : Spec.Ctx) : Abi.create P.spec c o.data =
    if Scant P init.length σ then .fail .empty else P.spec.create c (supplied P init.length σ) := by
  have words : behind P init.length σ = Abi.split 32 (Abi.words P.spec.creation.inputs) o.data := by
    unfold behind Abi.split
    refine List.map_congr_left fun i _ => ?_
    rw [h.code,Package.initcode,← List.drop_drop,List.drop_left]
  have size : (σ.buf .code).length < init.length + ample P ↔
      o.data.length < 32*Abi.words P.spec.creation.inputs ∧ P.spec.decoding.created = false := by
    rw [h.code,Package.initcode,List.length_append]
    unfold ample
    cases P.spec.decoding.created
    · simp only [and_true]; rw [if_neg Bool.false_ne_true]; omega
    · simp only [if_true,Bool.true_eq_false,and_false,iff_false]; omega
  have scant : Scant P init.length σ ↔ (o.data.length < 32*Abi.words P.spec.creation.inputs ∧ P.spec.decoding.created = false) ∨
      Abi.lies P.spec.creation.inputs o.data (Abi.split 32 (Abi.words P.spec.creation.inputs) o.data) = false := by
    unfold Scant
    rw [size,words,h.code,Package.initcode,List.drop_left]
  unfold Exec.supplied
  rw [words]
  simp only [scant]
  rw [h.code,Package.initcode,List.drop_left]
  rfl

theorem Leaf.Presumes.blank (h : l.Presumes P init σ o) :
    σ.base.ledger.state.current σ.frame.owner = fun _ => 0 := by
  rw [h.base,h.frame]
  change (o.world.ledger.transfer _ _ _).state.current o.me = _
  have : (o.world.ledger.transfer o.sender o.me o.value).state = o.world.ledger.state := by
    unfold World.Calls.Ledger.transfer; split <;> rfl
  rw [this]; exact h.lawful.storage

theorem Leaf.Presumes.placed (h : l.Presumes P init σ o) : l.Placed P σ Spec.State.empty where
  wf := h.wf
  path := h.path
  asks := h.asks
  safe := h.safe
  stands := by
    unfold Package.Stands
    rw [h.blank,h.bare]
    have : P.cells Spec.State.empty = fun _ => 0 := by
      funext c; exact P.cells_zero fun _ _ => rfl
    rw [this]
    exact .empty
  tick := h.tick

/-- What is known about a piece of memory is true. -/
theorem Chunk.known_den (code : ∃ tail, σ.buf .code = init ++ tail) (c : Chunk) :
    (c.known init).length = (c.den σ).length ∧
      ∀ (i : Nat) (b : UInt8), (c.known init)[i]? = some (some b) → (c.den σ)[i]? = some b := by
  have none_ : (List.replicate c.len (none : Option UInt8)).length = (c.den σ).length ∧
      ∀ (i : Nat) (b : UInt8), (List.replicate c.len (none : Option UInt8))[i]? = some (some b) → (c.den σ)[i]? = some b := by
    refine ⟨by rw [List.length_replicate]; exact (slice_length _ _ _).symm,fun i b h => ?_⟩
    rw [List.getElem?_replicate] at h; split at h <;> cases h
  have some_ {bs : Bytes} (e : bs = c.den σ) : (bs.map some).length = (c.den σ).length ∧
      ∀ (i : Nat) (b : UInt8), (bs.map some)[i]? = some (some b) → (c.den σ)[i]? = some b := by
    subst e
    refine ⟨List.length_map _,fun i b h => ?_⟩
    rw [List.getElem?_map,Option.map_eq_some_iff] at h
    obtain ⟨x,h,e⟩ := h
    cases e; exact h
  unfold Chunk.known
  split
  · next e =>
    split
    · next inside =>
      refine some_ ?_
      obtain ⟨tail,code⟩ := code
      unfold Chunk.den
      rw [e]
      change _ = EVM.slice (σ.buf .code) c.off c.len
      rw [code]
      unfold EVM.slice
      have part : ((init ++ tail).drop c.off).take c.len = (init.drop c.off).take c.len := by
        rw [List.drop_append_of_le_length (by omega),List.take_append_of_le_length (by rw [List.length_drop]; omega)]
      dsimp only
      rw [part,show c.len - ((init.drop c.off).take c.len).length = 0 by
        rw [List.length_take,List.length_drop]; omega]
      exact (List.append_nil _).symm
    · exact none_
  · next v e =>
    refine some_ ?_
    unfold Chunk.den
    rw [e]
    change _ = EVM.slice (write 32 (v % modulus)) _ _
    rw [show modulus = 256^32 by decide,write_mod]
  · next e =>
    have : c.den σ = List.replicate c.len 0 := by unfold Chunk.den; rw [e]; exact slice_nil _ _
    rw [this]
    refine ⟨by rw [List.length_replicate,List.length_replicate],fun i b h => ?_⟩
    rw [List.getElem?_replicate] at h ⊢
    split at h
    · next lt => rw [ite_eq_left lt]; cases h; rfl
    · cases h
  · exact none_

theorem Mem.known_den (code : ∃ tail, σ.buf .code = init ++ tail) (m : Mem) :
    (m.flatMap (Chunk.known init)).length = (m.den σ).length ∧
      ∀ (i : Nat) (b : UInt8), (m.flatMap (Chunk.known init))[i]? = some (some b) → (m.den σ)[i]? = some b := by
  induction m with
  | nil => exact ⟨rfl,fun i b h => by cases h⟩
  | cons c m ih =>
    have here := c.known_den code
    rw [List.flatMap_cons]
    change _ = (c.den σ ++ Mem.den σ m).length ∧ ∀ (i : Nat) (b : UInt8), _ → (c.den σ ++ Mem.den σ m)[i]? = some b
    refine ⟨by rw [List.length_append,List.length_append,here.1,ih.1],fun i b h => ?_⟩
    rw [List.getElem?_append] at h ⊢
    rw [here.1] at h
    split at h
    · next lt => rw [ite_eq_left lt]; exact here.2 i b h
    · next le => rw [ite_eq_right le]; exact ih.2 _ b h

theorem Leaf.Presumes.returns (h : l.Presumes P init σ o) (ok : l.carries P init = true) : P.Image (l.data.den σ) := by
  unfold Leaf.carries at ok
  split at ok
  · contradiction
  next m data =>
  rw [data]
  change P.Image (m.den σ)
  have ⟨len,known⟩ := Mem.known_den (init := init) (σ := σ) ⟨o.data,h.code⟩ m
  simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  obtain ⟨size,each⟩ := ok
  refine ⟨by rw [← len]; exact size,fun i free => ?_⟩
  by_cases lt : i < P.runtime.length
  rotate_left
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt lt),List.getElem?_eq_none (by rw [← len]; omega)]
  have a : (m.flatMap (Chunk.known init))[i]? = some ((m.flatMap (Chunk.known init))[i]'(by omega)) :=
    List.getElem?_eq_getElem _
  have b : P.runtime[i]? = some P.runtime[i] := List.getElem?_eq_getElem lt
  have there : ((((m.flatMap (Chunk.known init))[i]'(by omega)),P.runtime[i]),i) ∈
      ((m.flatMap (Chunk.known init)).zip P.runtime).zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?,List.getElem?_zip_eq_some]
    exact ⟨a,b⟩
  have one := each _ there
  simp only [Bool.or_eq_true,beq_iff_eq,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at one
  rcases one with one | ⟨g,mg,x,y⟩
  · rw [b]; exact known i _ (a.trans (congrArg some one))
  · have := free g mg; omega

theorem written_else {rows : List Row} {T : String} (none_ : ∀ r ∈ rows, r.table ≠ T) (w : Words) (p : Piece) (ks : List Nat) :
    written σ rows w T p ks = w T p ks := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    change (if (T = r.table ∧ p = r.part) ∧ _ then _ else written σ rows w T p ks) = _
    rw [ite_eq_right fun e => none_ r List.mem_cons_self e.1.1.symm]
    exact ih fun x m => none_ x (List.mem_cons_of_mem _ m)

theorem written_graves (h : Hole) (v : Nat) {rows : List Row} (same : ∀ r ∈ rows, r.table = h.field → r.part = h.part →
    r.keys.map (W.den σ) = h.keys → r.value.den σ = v)
    (some_ : ∃ r ∈ rows, (r.table = h.field ∧ r.part = h.part) ∧ r.keys.map (W.den σ) = h.keys) (w : Words) :
    written σ rows w h.field h.part h.keys = v := by
  induction rows with
  | nil => obtain ⟨_,m,_⟩ := some_; cases m
  | cons r rows ih =>
    change (if (h.field = r.table ∧ h.part = r.part) ∧ h.keys = r.keys.map (W.den σ) then r.value.den σ else written σ rows w _ _ _) = _
    by_cases here : (r.table = h.field ∧ r.part = h.part) ∧ r.keys.map (W.den σ) = h.keys
    · rw [ite_eq_left ⟨⟨here.1.1.symm,here.1.2.symm⟩,here.2.symm⟩]
      exact same r List.mem_cons_self here.1.1 here.1.2 here.2
    · rw [ite_eq_right fun e => here ⟨⟨e.1.1.symm,e.1.2.symm⟩,e.2.symm⟩]
      refine ih (fun x m => same x (List.mem_cons_of_mem _ m)) ?_
      obtain ⟨x,m,e⟩ := some_
      rcases List.mem_cons.mp m with rfl | m
      · exact absurd e here
      · exact ⟨x,m,e⟩

omit H in
theorem Leaf.graves_mem {r : Row} (m : r ∈ l.graves P) : ∃ h ∈ P.holes, ∃ w, l.fills h = some w ∧ r = ⟨h.field,h.keys.map .lit,w,h.part⟩ := by
  obtain ⟨h,mh,e⟩ := List.mem_filterMap.mp m
  rw [Option.map_eq_some_iff] at e
  obtain ⟨w,fill,e⟩ := e
  exact ⟨h,mh,w,fill,e.symm⟩

/-- The storage does not see what the constructor writes to the code. -/
theorem kept_graves (apart : P.codeOnly = true) {rows : List Row} {s t : Spec.State}
    (wrote : Wrote P σ (rows ++ l.graves P) s t) : Held P σ rows s t := by
  simp only [Package.codeOnly,List.all_eq_true,Bool.and_eq_true,bne_iff_ne] at apart
  intro x there ks valid
  have none_ : ∀ r ∈ l.graves P, r.table ≠ x.1 := fun r m => by
    obtain ⟨h,mh,_,_,rfl⟩ := l.graves_mem m
    exact fun e => (apart h mh).1.2 _ there e.symm
  rw [wrote.kept x there ks valid,written_append]
  clear wrote
  generalize x.2.part = q
  induction rows with
  | nil => exact written_else none_ _ q _
  | cons r rows ih =>
    change (if _ then _ else written σ rows (written σ (l.graves P) _) x.1 q ks) = if _ then _ else written σ rows _ x.1 q ks
    rw [ih]

theorem Leaf.fills_den (wf : σ.WF) (holds : l.state.holds σ) {h : Hole} (le : h.bytes ≤ 32) {w : W} (fill : l.fills h = some w) :
    EVM.read h.bytes ((l.data.den σ).drop h.start) = w.den σ := by
  unfold Leaf.fills at fill
  split at fill <;> try contradiction
  next m data =>
  rw [data,show Out.den σ (.parts m) = m.den σ from rfl]
  dsimp only at fill
  rw [← read_slice]
  split at fill
  · next e =>
    have := Mem.toWord_read wf fill
    rw [e] at this ⊢
    rwa [Mem.slice_den] at this
  · have size : (m.slice h.start h.bytes).size = h.bytes := by rw [Mem.size_den σ,Mem.slice_den,slice_length]
    obtain ⟨v,number,rfl⟩ := Option.map_eq_some_iff.mp fill
    have := Mem.number_den wf (by rw [size]; exact le) number
    rw [size,Mem.slice_den] at this
    rw [W.unmask_den wf holds]
    exact this.symm

/-- The code that the constructor returns holds the fields of its last state. -/
theorem Leaf.graves_fixed (wf : σ.WF) (holds : l.state.holds σ) (agrees : l.agrees P = true) (apart : P.codeOnly = true) {rows : List Row}
    (places : ∀ r ∈ rows, ∃ x ∈ P.places, x.1 = r.table) {s t : Spec.State}
    (wrote : Wrote P σ (rows ++ l.graves P) s t) : P.Fixed (l.data.den σ) t := by
  simp only [Leaf.agrees,List.all_eq_true,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at agrees
  simp only [Package.codeOnly,List.all_eq_true,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at apart
  intro h mh
  obtain ⟨⟨⟨_,le,small⟩,_⟩,short⟩ := apart h mh
  obtain ⟨some_,same⟩ := agrees h mh
  obtain ⟨w,fill⟩ := Option.isSome_iff_exists.mp some_
  rw [Leaf.fills_den wf holds le fill,← spread_of t h.field short h.keys]
  refine Eq.symm ((wrote _ (P.parts_hole mh) h.keys (.inr ⟨_,mh,rfl,rfl⟩)).trans ?_)
  rw [written_append,written_else (T := h.field) fun r m e => ?_]
  · refine written_graves h _ (fun r m a b c => ?_)
      ⟨⟨h.field,h.keys.map .lit,w,h.part⟩,List.mem_filterMap.mpr ⟨h,mh,by rw [fill]; rfl⟩,⟨rfl,rfl⟩,lits_den small⟩ _
    obtain ⟨g,mg,v,fg,rfl⟩ := l.graves_mem m
    dsimp only at a b c
    rw [lits_den (apart g mg).1.1.2.2] at c
    have := ((same g mg).resolve_left fun x => x.elim (fun x => x.elim (· a.symm) (· c.symm)) (· b.symm))
    rw [fill,fg] at this
    cases this; rfl
  · obtain ⟨x,mx,ex⟩ := places r m
    exact (apart h mh).1.2 x mx (ex.trans e)

omit H in
theorem Leaf.lays_is {L : Lowered} (h : l.lays P L = true) :
    ∃ K, l.lower P true = .ok K ∧ L = {K with writes := K.writes ++ l.graves P} := by
  unfold Leaf.lays Leaf.laid at h
  cases e : l.lower P true with
  | error => rw [e] at h; cases h
  | ok K => rw [e] at h; exact ⟨K,rfl,(of_decide_eq_true h).symm⟩

end Exec

open Exec in
theorem Package.checkInit_sound {P : Package} {init : Bytes} {n need fuel : Nat} {part : Part}
    (ok : P.checkInit init n need fuel part = true)
    (all : ∀ y ∈ part, Founding P n y.1 y.2) : P.Built init need := by
  simp only [checkInit,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl,sane⟩,fits⟩,size⟩,deposit⟩,apart⟩,run⟩,each⟩ := ok
  have wire : P.spec.creation.inputs.all Abi.Slot.taken = true := by
    simp only [Package.sane,Abi.static,Bool.and_eq_true] at sane
    exact sane.2.1.1.1.1.1.1.2
  have complete : P.housed = true := by
    simp only [Package.sane,Bool.and_eq_true] at sane
    exact sane.1.2
  have formed : P.layout.WellFormed := by
    simp only [Package.sane,Bool.and_eq_true] at sane
    exact sane.1.1
  have clear : P.holes.all (0 < ·.start) = true := by
    simp only [Package.codeOnly,List.all_eq_true,Bool.and_eq_true] at apart ⊢
    exact fun h m => (apart h m).1.1.1
  refine ⟨complete,formed,size,deposit,clear,fun c args ok => Abi.create_encoded fits wire (by omega) ok c,?_⟩
  split at run
  · next ls eq =>
    simp only [decide_eq_true_eq] at run
    subst run
    refine ⟨fuel,_,eq,fun l m => ?_⟩
    obtain ⟨⟨l,L⟩,my,rfl⟩ := List.mem_map.mp m
    have here := List.all_eq_true.mp each _ my
    simp only [Bool.and_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none,List.isEmpty_iff] at here
    obtain ⟨⟨⟨⟨⟨plain,none_⟩,cap⟩,price⟩,low⟩,out⟩ := here
    have once : l.loops = false := by unfold Leaf.loops; rw [none_.1]
    have none_ : l.epochs = [] := by
      unfold Leaf.epochs Leaf.past
      rw [once,none_.1,none_.2]; rfl
    refine ⟨plain,cap,price,fun {H} σ o h => ?_⟩
    have cond := all _ my
    match L, low, cond with
    | .closed, _, no | .barred _, _, no | .fitted .., _, no => exact no.elim
    | .void, _, void => exact (void σ h.wf h.path).elim
    | .table L, low, cond =>
    obtain ⟨K,lk,rfl⟩ := l.lays_is low
    have ⟨eqs,_,stand⟩ := lower_holds sane h.placed (fun no => by cases no) .empty (fun e m => by rw [none_] at m; contradiction) lk
    have ask := cond σ h.wf h.path ⟨eqs.reads,eqs.fits,eqs.same,eqs.fields,eqs.small,eqs.later⟩ (by rw [h.frame]; rfl)
      (by rw [h.code,Package.initcode,List.length_append]; omega) h.tick
    unfold Leaf.Founds at ask
    unfold Leaf.Begins
    dsimp only at ask ⊢
    rw [h.flow]
    cases k : l.kind with
    | fault => rw [k] at ask; exact ask
    | reverted =>
      rw [k] at ask
      rcases ask with ⟨scant,none_⟩ | ⟨full,ask⟩
      · rw [ite_eq_left scant]; exact ⟨.empty,.now,congrArg _ none_⟩
      · rw [ite_eq_right full]; exact ask
    | returned =>
      rw [k] at ask
      obtain ⟨full,r,flow,logs,state,backs⟩ := ask
      rw [ite_eq_right full]
      have out : l.carries P init = true ∧ l.agrees P = true := by simpa [k] using out
      refine ⟨h.returns out.1,r,flow,Spec.create_valid flow,l.graves_fixed h.wf h.path out.2 apart (l.lower_places lk) state,backs,logs,?_⟩
      have good : Spec.Proper P.spec r.state := by
        have := Spec.create_holds (Package.housed_keyed complete) (c := ctx σ.base σ.frame)
          (by rw [h.base,h.frame]; exact h.lawful.real) (supplied P init.length σ)
        rw [flow] at this; exact this
      have epoch : l.state.epoch = 0 := by
        unfold Leaf.plain at plain
        simp only [Bool.and_eq_true,decide_eq_true_eq] at plain
        exact plain.1.1
      have stand := stand once r.state
        (by unfold Leaf.tables Val.tables; rw [epoch,ite_eq_left rfl]; exact kept_graves apart state) (.of_proper good)
      rw [epoch,h.bare] at stand
      rwa [show σ.store 0 = fun _ => 0 from h.blank] at stand
  · cases run

end Hence.Core

import Hence.Core.Spec.Meaning
import Hence.EVM.Keccak
import Hence.EVM.Storage

/-! How values of a specification travel in calldata, return data, errors and
logs. This file is part of the statement of every certificate.

Everything that a contract sends out is described, strings included. Its arguments can
be strings of a bounded length. Answers of other contracts have only static types, and
nobody receives an array of strings. `Abi.static` rejects the rest, so such a package
cannot be certified by this version. -/
namespace Hence.Core.Abi
open EVM Spec

def Wire.static : Wire → Bool
  | .string => false
  | _ => true

def Wire.words : Wire → Nat
  | .pair => 2
  | _ => 1

/-- The word that carries a value. The bytes of a `bytes4` stand at the left end of the word, and zeros behind them. -/
def Wire.word : Wire → Nat → Nat
  | .bytes count, v => v * 2^(8*(32-count))
  | _, v => v

/-- The value that a word carries. A word with something behind the bytes of its type carries none: it is read as `2^256`,
and no type of these has this value. -/
def Wire.value : Wire → Nat → Nat
  | .bytes count, w => if w % 2^(8*(32-count)) = 0 then w / 2^(8*(32-count)) else modulus
  | _, w => w

def words (slots : List Slot) : Nat := ((flat slots).map fun s => Wire.words s.wire).sum

/-- Calldata words in order, after the selector. -/
def head (data : Bytes) (n : Nat) : List Nat :=
  (List.range n).map fun i => read 32 (data.drop (4+32*i))

/-- Groups the two words of a pair. Every other word is one value. -/
def values : List Slot → List Nat → List Nat
  | s :: ss, w :: ws =>
    match s.wire, ws with
    | .pair, l :: ws => (w*modulus+l) :: values ss ws
    | x, ws => Wire.value x w :: values ss ws
  | _, _ => []

/-- The method selected by the first four bytes. -/
def target (p : Core.Spec) (data : Bytes) : Option Method :=
  if data.length < 4 then none else
  p.methods.find? (fun m => methodID m.canonical = read 4 data)

/-- The word `o` of the head says where a string begins, counted from the first byte of the
arguments. There stands its length, then its bytes. The whole string lies inside of the arguments.
The bound on `o` is that of Solidity, and `inside_real` shows that it refuses nothing more. -/
def inside (args : Bytes) (o : Nat) : Bool :=
  decide (o < 2^64 ∧ o + 32 + read 32 (args.drop o) ≤ args.length)

/-- An input of `2^64` bytes costs more gas than a block has. Below that length only one question is left:
whether the string lies inside of the arguments. -/
theorem inside_real {args : Bytes} (real : args.length < 2^64) (o : Nat) :
    inside args o = decide (o + 32 + read 32 (args.drop o) ≤ args.length) := by
  unfold inside
  rw [decide_eq_decide]
  exact ⟨fun h => h.2,fun h => ⟨by omega,h⟩⟩

/-- The number of this string. What follows its last byte does not matter. -/
def textAt (args : Bytes) (o : Nat) : Nat :=
  pack (((args.drop (o+32)).take (read 32 (args.drop o))).map (·.toNat))

/-- The strings that the words `ws` of the head name lie inside of the arguments. -/
def lies (slots : List Slot) (args : Bytes) (ws : List Nat) : Bool :=
  ((flat slots).zip (values (flat slots) ws)).all fun (s,w) =>
    match s.wire with
    | .string => inside args w
    | _ => true

/-- The arguments whose head has the words `ws`. -/
def received (slots : List Slot) (args : Bytes) (ws : List Nat) : List Nat :=
  ((flat slots).zip (values (flat slots) ws)).map fun (s,w) =>
    match s.wire with
    | .string => textAt args w
    | _ => w

/-- The values that old code reads: with `wide` each one is cut to its wire. -/
def cuts (wide : Bool) (slots : List Slot) (vs : List Nat) : List Nat :=
  if wide then ((flat slots).zip vs).map fun (s,v) => s.wire.cut v else vs

/-- The arguments that old code reads. -/
def trim (d : Spec.Decoding) (slots : List Slot) (vs : List Nat) : List Nat := cuts d.wide slots vs

/-- Surplus calldata is ignored, as by every Solidity contract. The tails of strings may stand in any
order and share bytes, but none of them reaches behind the end of the calldata. A source for old code can say that
missing bytes of the head are zeros, and that values are cut, see `Spec.Decoding`. -/
def input (p : Core.Spec) (data : Bytes) : Spec.Input :=
  if data = [] then .plain else
  match target p data with
  | none => if p.receiver.isSome then .plain else .invalid
  | some m =>
    let ws := head data (words m.inputs)
    if (data.length < 4+32*words m.inputs ∧ p.decoding.short = false) ∨ lies m.inputs (data.drop 4) ws = false then .invalid
    else .method m.canonical (trim p.decoding m.inputs (received m.inputs (data.drop 4) ws))

@[simp] theorem trim_strict (slots : List Slot) (vs : List Nat) : trim {} slots vs = vs := rfl

/-- A value that fits its wire stays as it is. -/
theorem cut_carries {w : Spec.Wire} {n : Nat} (h : w.carries n = true) : w.cut n = n := by
  cases w <;> simp only [Spec.Wire.carries,Spec.Wire.cut,decide_eq_true_eq] at h ⊢
  case uint => exact Nat.mod_eq_of_lt h
  case int bits => exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))
  case address => exact Nat.mod_eq_of_lt h
  all_goals split <;> omega

/-- Values of the right types are read alike by every decoding. -/
theorem cuts_accepts {wide : Bool} {slots : List Slot} {vs : List Nat} (h : Spec.accepts slots vs = true) :
    cuts wide slots vs = vs := by
  unfold cuts
  split
  · unfold Spec.accepts at h
    simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
    obtain ⟨len,each⟩ := h
    generalize flat slots = fs at len each ⊢
    induction fs generalizing vs with
    | nil => cases vs with
      | nil => rfl
      | cons => cases len
    | cons s fs ih => cases vs with
      | nil => cases len
      | cons v vs =>
        simp only [List.zip_cons_cons,List.map_cons]
        have one := each (s,v) (by simp)
        simp only [Spec.Slot.accepts,Bool.and_eq_true] at one
        rw [cut_carries one.2,ih (by simpa using len) fun x m => each x (by simp [m])]
  · rfl

theorem trim_accepts {d : Spec.Decoding} {slots : List Slot} {vs : List Nat} (h : Spec.accepts slots vs = true) :
    trim d slots vs = vs := cuts_accepts h

/-- Without such a word in the source every call has to be properly encoded. -/
theorem input_strict {p : Core.Spec} (h : p.decoding = {}) (data : Bytes) : input p data =
    if data = [] then .plain else
    match target p data with
    | none => if p.receiver.isSome then .plain else .invalid
    | some m =>
      let ws := head data (words m.inputs)
      if data.length < 4+32*words m.inputs ∨ lies m.inputs (data.drop 4) ws = false then .invalid
      else .method m.canonical (received m.inputs (data.drop 4) ws) := by
  unfold input
  simp only [h,and_true,trim_strict]

/-- A properly encoded call means the same under every decoding: all bytes of the arguments are there, and each value
    has its type. So a caller who encodes properly may read the specification as if the source had no `decodes`. -/
theorem input_proper {p : Core.Spec} {data : Bytes} {m : Spec.Method} (chosen : target p data = some m)
    (long : 4 + 32*words m.inputs ≤ data.length)
    (typed : Spec.accepts m.inputs (received m.inputs (data.drop 4) (head data (words m.inputs))) = true) :
    input p data = input {p with decoding := {}} data := by
  have some_ : data ≠ [] := by rintro rfl; simp at long
  have chosen' : target {p with decoding := {}} data = some m := chosen
  unfold input
  rw [ite_eq_right some_,ite_eq_right some_,chosen,chosen']
  dsimp only
  simp only [Nat.not_lt.mpr long,false_and,false_or,trim_accepts typed]

/-- The first `n` pieces of `w` bytes. -/
def split (w n : Nat) (data : Bytes) : List Nat :=
  (List.range n).map fun i => read w (data.drop (w*i))

/-- What the specification says about a creation, if `data` follows the creation code. The bytes are decoded like
calldata: surplus bytes are ignored and strings may stand anywhere, but arguments that do not lie inside of `data`
make the creation fail. So does a value outside of its type, see `Spec.Method.flow`. Old code may read them as `input` does
with `Spec.Decoding`. -/
noncomputable def create (p : Core.Spec) (c : Spec.Ctx) (data : Bytes) : Spec.Flow :=
  let slots := p.creation.inputs
  let ws := split 32 (words slots) data
  if (data.length < 32*words slots ∧ p.decoding.created = false) ∨ lies slots data ws = false then .fail .empty
  else p.create c (trim p.decoding slots (received slots data ws))

theorem create_strict {p : Core.Spec} (h : p.decoding = {}) (c : Spec.Ctx) (data : Bytes) : create p c data =
    let slots := p.creation.inputs
    let ws := split 32 (words slots) data
    if data.length < 32*words slots ∨ lies slots data ws = false then .fail .empty
    else p.create c (received slots data ws) := by
  unfold create
  simp only [h,and_true,trim_strict]

/-- The bytes `data` have all the arguments `args`, and these have the right types. -/
def Decodes (p : Core.Spec) (data : Bytes) (args : List Nat) : Prop :=
  let slots := p.creation.inputs
  let ws := split 32 (words slots) data
  (32*words slots ≤ data.length ∨ p.decoding.created = true) ∧ lies slots data ws = true ∧
    trim p.decoding slots (received slots data ws) = args ∧ accepts slots args = true

/-- Only then a creation can succeed. -/
theorem create_done {p : Core.Spec} {c : Spec.Ctx} {data : Bytes} {r : Spec.Outcome}
    (h : (create p c data).Permits [] (.success r)) :
    ∃ args, Decodes p data args ∧ (p.create c args).Permits [] (.success r) := by
  have nothing {why : Failure} (h : (Spec.Flow.fail why).Permits [] (.success r)) : False := by
    obtain ⟨g,e,rfl⟩ := h
    cases e
  unfold create at h
  dsimp only at h
  split at h
  · exact (nothing h).elim
  next full =>
  have ⟨long,inside⟩ := not_or.mp full
  have long : 32*words p.creation.inputs ≤ data.length ∨ p.decoding.created = true := by
    by_cases e : 32*words p.creation.inputs ≤ data.length
    · exact .inl e
    · right
      cases s : p.decoding.created
      · exact absurd ⟨by omega,s⟩ long
      · rfl
  refine ⟨_,⟨long,Bool.not_eq_false _ ▸ inside,rfl,?_⟩,h⟩
  unfold Spec.create Method.flow at h
  split at h
  · exact (nothing h).elim
  · next ok => exact Classical.not_not.mp ok

/-- The string with this number, see `Spec.pack`. -/
def unpack (n : Nat) : Bytes :=
  if n = 0 then [] else unpack ((n-1)/256) ++ [UInt8.ofNat ((n-1)%256)]

theorem unpack_pack (bs : List Nat) (small : ∀ b ∈ bs, b < 256) : unpack (pack bs) = bs.map UInt8.ofNat := by
  obtain ⟨cs,rfl⟩ : ∃ cs, bs = List.reverse cs := ⟨bs.reverse,bs.reverse_reverse.symm⟩
  induction cs with
  | nil => rw [unpack]; rfl
  | cons c cs ih =>
    have ih := ih fun b m => small b (by simp only [List.mem_reverse,List.mem_cons] at m ⊢; exact .inr m)
    have low : c < 256 := small c (by simp)
    have step : pack (c :: cs).reverse = 256 * pack cs.reverse + c + 1 := by
      unfold pack; rw [List.reverse_cons,List.foldl_append]; rfl
    rw [unpack,step,ite_eq_right (by omega),Nat.add_sub_cancel,show (256 * pack cs.reverse + c) / 256 = pack cs.reverse by omega,
      show (256 * pack cs.reverse + c) % 256 = c by omega,ih,List.reverse_cons,List.map_append]
    rfl

/-- Zeros fill the last word. -/
def padded (bs : Bytes) : Bytes := bs ++ List.replicate ((32-bs.length%32)%32) 0

/-- A string behind the head: its length in bytes, then the bytes. -/
def text (bs : Bytes) : Bytes := write 32 bs.length ++ padded bs

def tail (s : Slot) (v : Nat) : Bytes :=
  match s.wire with
  | .string => text (unpack v)
  | _ => []

/-- The head has the words of static values. For a string it has the position
where its tail begins, `next` for the first of them. -/
def heads (next : Nat) : List (Slot × Nat) → Bytes
  | [] => []
  | (s,v) :: rest =>
    (match s.wire with
    | .string => write 32 next
    | w => write (32*Wire.words w) (Wire.word w v)) ++ heads (next + (tail s v).length) rest

/-- Values in the order of a signature. Positions count from the first byte. -/
def layout (args : List (Slot × Nat)) : Bytes :=
  heads (32 * (args.map fun (s,_) => Wire.words s.wire).sum) args ++ args.flatMap fun (s,v) => tail s v

def encode (slots : List Slot) (vs : List Nat) : Bytes := layout ((flat slots).zip vs)

theorem heads_static {args : List (Slot × Nat)} (all : ∀ a ∈ args, Wire.static a.1.wire = true) (next : Nat) :
    heads next args = args.flatMap fun (s,v) => write (32*Wire.words s.wire) (Wire.word s.wire v) := by
  induction args generalizing next with
  | nil => rfl
  | cons a args ih =>
    obtain ⟨s,v⟩ := a
    have here := all _ List.mem_cons_self
    rw [heads,List.flatMap_cons,ih fun a m => all a (List.mem_cons_of_mem _ m)]
    congr 1
    split
    · next e => dsimp only at here; rw [e] at here; cases here
    · rfl

theorem tails_static {args : List (Slot × Nat)} (all : ∀ a ∈ args, Wire.static a.1.wire = true) :
    (args.flatMap fun (s,v) => tail s v) = [] := by
  rw [List.flatMap_eq_nil_iff]
  intro (s,v) m
  have here := all _ m
  dsimp only at here ⊢
  unfold tail
  split
  · next e => rw [e] at here; cases here
  · rfl

/-- Without strings the words simply follow each other. -/
theorem layout_static {args : List (Slot × Nat)} (all : ∀ a ∈ args, Wire.static a.1.wire = true) :
    layout args = args.flatMap fun (s,v) => write (32*Wire.words s.wire) (Wire.word s.wire v) := by
  rw [layout,heads_static all,tails_static all,List.append_nil]

theorem encode_static {slots : List Slot} (all : slots.all (fun s => Wire.static s.wire) = true) (vs : List Nat) :
    encode slots vs = ((flat slots).zip vs).flatMap fun (s,v) => write (32*Wire.words s.wire) (Wire.word s.wire v) := by
  refine layout_static fun a m => ?_
  have m := (List.of_mem_zip m).1
  obtain ⟨s,ms,m⟩ := List.mem_flatMap.mp m
  have here := List.all_eq_true.mp all _ ms
  rw [(List.mem_replicate.mp m).2]; exact here

def utf8 (s : String) : Bytes := s.toUTF8.toList

/-- `Error(string)`, the form every client understands. -/
def message (s : String) : Bytes := write 4 0x08c379a0 ++ write 32 32 ++ text (utf8 s)

def failure (p : Core.Spec) : Failure → Bytes
  | .empty | .invalid => []
  | .text m => message m
  | .passed data => data
  | .error name args =>
    match p.errors.find? (·.name == name) with
    | some d => write 4 (methodID d.canonical) ++ encode d.inputs args
    | none => []

/-- Arguments paired with their declaration, arrays written out. -/
def entries (e : Event) (args : List Nat) : List ((Slot × Bool) × Nat) :=
  (e.inputs.flatMap fun (s,b) => (flat [s]).map (·,b)).zip args

def log (p : Core.Spec) (self : Nat) (l : Log) : EVM.Storage.Log :=
  match p.events.find? (·.name == l.event) with
  | some e =>
    let es := entries e l.args
    ⟨self,keccak (utf8 e.canonical) :: (es.filter (·.1.2)).map (fun ((s,_),v) => Wire.word s.wire v),
      layout ((es.filter (!·.1.2)).map fun ((s,_),v) => (s,v))⟩
  | none => ⟨self,[],[]⟩

/-- The outputs of a method, known from its signature. -/
def outputs (p : Core.Spec) : Spec.Input → List Slot
  | .method sig _ => ((p.methods.find? (·.canonical == sig)).map (·.outputs)).getD []
  | _ => []

def Slot.static (s : Slot) : Bool := Wire.static s.wire

/-- What `layout` describes. An array of strings has positions of its own. -/
def Slot.sent (s : Slot) : Bool := Slot.static s || s.count.isNone

/-- What `input` describes. The type of a string bounds its length. -/
def Slot.taken (s : Slot) : Bool := Slot.static s || (s.count.isNone && s.ty matches .text _)

/-- The most bytes that a value needs behind the head. -/
def Slot.reach (s : Slot) : Nat :=
  match s.wire, s.ty with
  | .string, .text most => 32 + 32*((most+31)/32)
  | _, _ => 0

/-- The most bytes that arguments of these types need. -/
def size (slots : List Slot) : Nat := 32*words slots + ((flat slots).map Slot.reach).sum

/-- An indexed argument must fit one topic. -/
def Event.static (e : Event) : Bool :=
  e.inputs.all fun (s,indexed) =>
    if indexed then Slot.static s && s.count.isNone && s.wire != .pair else Slot.sent s

/-- The answers of other contracts have static types. -/
def Body.static : Body → Bool
  | .stop | .ret _ => true
  | .step _ _ (.call _ m _ _ _ _ _) rest => m.inputs.all Slot.sent && m.outputs.all Slot.static && Body.static rest
  | .step _ _ (.create _ inputs _ _ _) rest => inputs.all Slot.sent && Body.static rest
  | .step _ _ _ rest => Body.static rest
  | .branch _ _ yes no rest => Body.static yes && Body.static no && Body.static rest
  | .inline _ _ _ _ body rest => Body.static body && Body.static rest

/-- Everything this version can state, and selectors that tell methods apart. -/
def static (p : Core.Spec) : Bool :=
  p.methods.all (fun m => m.inputs.all Slot.taken && m.outputs.all Slot.sent && Body.static m.body) &&
  p.creation.inputs.all Slot.taken && Body.static p.creation.body && p.receive.all (Body.static ·.body) &&
  p.errors.all (·.inputs.all Slot.sent) &&
  p.events.all Event.static &&
  decide (p.methods.map fun m => methodID m.canonical).Nodup &&
  decide (p.methods.map (·.canonical)).Nodup

/-- Every value of this wire type fits the words that carry it. -/
def fits : Wire → Bool
  | .uint bits | .int bits => bits ≤ 256
  | .bytes count => count ≤ 32
  | .string => false
  | _ => true

/-! ### Without strings

The words of the head are the arguments then, and nothing else is read. -/

theorem flat_static {slots : List Slot} (all : slots.all Slot.static = true) :
    ∀ s ∈ flat slots, Wire.static s.wire = true := by
  intro s m
  obtain ⟨t,mt,m⟩ := List.mem_flatMap.mp m
  have here := List.all_eq_true.mp all _ mt
  rw [(List.mem_replicate.mp m).2]; exact here

theorem lies_static {slots : List Slot} (all : slots.all Slot.static = true) (args : Bytes) (ws : List Nat) :
    lies slots args ws = true := by
  refine List.all_eq_true.mpr fun (s,w) m => ?_
  have here := flat_static all s (List.of_mem_zip m).1
  dsimp only
  split
  · next e => rw [e] at here; cases here
  · rfl

theorem values_length (ss : List Slot) (ws : List Nat) : (values ss ws).length ≤ ss.length := by
  fun_induction values ss ws <;> simp_all only [List.length_cons,List.length_nil,Nat.zero_le,Nat.add_le_add_iff_right]

theorem received_static {slots : List Slot} (all : slots.all Slot.static = true) (args : Bytes) (ws : List Nat) :
    received slots args ws = values (flat slots) ws := by
  have all := flat_static all
  unfold received
  have short := values_length (flat slots) ws
  generalize values (flat slots) ws = vs at short
  generalize flat slots = ss at all short
  induction vs generalizing ss with
  | nil => simp
  | cons v vs ih =>
    cases ss with
    | nil => cases short
    | cons s ss =>
      rw [List.zip_cons_cons,List.map_cons,ih ss (fun s m => all s (List.mem_cons_of_mem _ m)) (Nat.le_of_succ_le_succ short)]
      have here := all s List.mem_cons_self
      congr 1
      dsimp only
      split
      · next e => rw [e] at here; cases here
      · rfl

/-- A method without strings among its arguments reads its input as it always did. -/
theorem input_static {p : Core.Spec} {data : Bytes} (strict : p.decoding = {}) (all : ∀ m ∈ p.methods, m.inputs.all Slot.static = true) :
    input p data = if data = [] then .plain else match target p data with
      | none => if p.receiver.isSome then .plain else .invalid
      | some m => if data.length < 4+32*words m.inputs then .invalid
        else .method m.canonical (values (flat m.inputs) (head data (words m.inputs))) := by
  rw [input_strict strict]
  split
  · rfl
  split
  · rfl
  · next m t =>
    have mem : m ∈ p.methods := by
      unfold target at t
      split at t
      · cases t
      · exact List.mem_of_find?_eq_some t
    dsimp only
    rw [lies_static (all m mem),received_static (all m mem)]
    simp only [Bool.true_eq_false,or_false]

theorem size_static {slots : List Slot} (all : slots.all Slot.static = true) : size slots = 32*words slots := by
  have all := flat_static all
  have none_ : ((flat slots).map Slot.reach).sum = 0 := by
    generalize flat slots = ss at all
    induction ss with
    | nil => rfl
    | cons s ss ih =>
      rw [List.map_cons,List.sum_cons,ih fun s m => all s (List.mem_cons_of_mem _ m)]
      have here := all s List.mem_cons_self
      unfold Slot.reach
      split
      · next e _ => rw [e] at here; cases here
      · rfl
  rw [size,none_,Nat.add_zero]

end Hence.Core.Abi

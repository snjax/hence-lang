import Lean
import Contracts

/- Closed ABI of the experiment. The specification has no bucket indices.
   Every input word is read in the current CALL frame. -/
namespace Dispatch
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

structure Input where
  size : Nat
  value : Nat
  load : Nat → Nat

def calldata (bs : List UInt8) (value : Nat) : Input :=
  ⟨bs.length, value, fun off =>
    (List.range 32).foldl (fun acc i => acc * 256 + (bs[off+i]?.getD 0).toNat) 0⟩

def Input.sig (d : Input) := d.load 0 >>> 224

structure Method where
  sel : Nat
  payable : Bool
  args : List ABI.Word
  guardPC : Nat
  body : Nat

abbrev Labels := List (Nat × Nat × Nat)
def bind (api : PublicABI.Interface) (labels : Labels) : List Method :=
  api.methods.zipWith (fun (e, args) (sel, pc, body) =>
    ⟨sel, e.kind == "payable", args, pc, body⟩) labels

-- Solidity's static ABI rules. The specification is independent of the
-- order, number and shape of instructions used to check these predicates.
def canonical (x : Nat) : ABI.Word → Bool
  | .uint => true
  | .addr => decide (x < 2^160)
  | .boolean => decide (x < 2)
  | .int128 => decide (x < 2^127 ∨ (2^256 - 2^127 ≤ x ∧ x < 2^256))

def valid (d : Input) (m : Method) : Bool :=
  (m.payable || d.value == 0) &&
  decide (4 + m.args.length * 32 ≤ d.size) &&
  m.args.zipIdx.all (fun (t,i) => canonical (d.load (4+32*i)) t)

inductive Test
  | noValue
  | atLeast (n : Nat)
  | unsigned (off bits : Nat)
  | signed128 (off : Nat)

def argCheck : ABI.Word × Nat → Option Test
  | (arg,i) =>
    let off := 4 + 32*i
    match arg with
    | .uint => none
    | .addr => some (.unsigned off 160)
    | .boolean => some (.unsigned off 1)
    | .int128 => some (.signed128 off)

def tests (m : Method) : List Test :=
  (if m.payable then [] else [.noValue]) ++ [.atLeast (4 + m.args.length*32)] ++
  m.args.zipIdx.filterMap argCheck

def accepts (d : Input) : Test → Bool
  | .noValue => d.value == 0
  | .atLeast n => decide (n ≤ d.size)
  | .unsigned off bits => decide (d.load off < 2^bits)
  | .signed128 off =>
    let x := d.load off
    decide (x < 2^127 ∨ (2^256 - 2^127 ≤ x ∧ x < 2^256))

theorem valid_eq (d : Input) (m : Method) :
    valid d m = (tests m).all (accepts d) := by
  have args (xs : List (ABI.Word × Nat)) :
      xs.all (fun (t,i) => canonical (d.load (4+32*i)) t) =
      (xs.filterMap argCheck).all (accepts d) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rcases x with ⟨arg,i⟩
      rw [List.all_cons, ih]
      cases arg <;> rfl
  unfold valid tests
  rw [args]
  cases h : m.payable <;>
    simp only [ite_true, ite_false, Bool.false_eq_true, List.all_append, List.all_cons, List.all_nil, accepts, Bool.and_true, Bool.true_and, Bool.true_or, Bool.false_or, Bool.and_assoc]

inductive Result
  | enter (pc : Nat) (stack : List Nat)
  | revert
  | invalid

def bySelector (ms : List Method) (d : Input) : Result :=
  match ms.find? (fun m => d.sig == m.sel) with
  | none => .revert
  | some m => if valid d m then .enter m.body [d.sig] else .revert

def spec (ms : List Method) (recv : Option Nat) (d : Input) : Result :=
  match recv with
  | none => bySelector ms d
  | some pc => if d.size = 0 then .enter (pc+1) [] else bySelector ms d

/- Partial EVM semantics up to the first instruction of a validated body.
   No MLOAD is in this fragment. The constant stores in the Vyper prologue
   can be projected away. All remaining unhandled instructions fail closed
   as invalid, which cannot equal revert. Assume sufficient gas. -/
inductive Exit
  | edge (pc : Nat) (s : List Nat)
  | next (s : List Nat)
  | revert
  | invalid

def flag (p : Prop) [Decidable p] : Nat := if p then 1 else 0
def M : Nat := 2^256
def sext (x : Nat) : Nat :=
  let low := x % 2^128
  if low < 2^127 then low else low + (2^256 - 2^128)

def block (d : Input) : List Nat → List Nat → Exit
  | [], s => .next s
  | 0x01::r, x::y::s => block d r ((x+y)%M::s)
  | 0x02::r, x::y::s => block d r ((x*y)%M::s)
  | 0x06::r, x::y::s => block d r ((if y = 0 then 0 else x%y)::s)
  | 0x0b::r, 15::x::s => block d r (sext x::s)
  | 0x10::r, x::y::s => block d r (flag (x < y)::s)
  | 0x14::r, x::y::s => block d r (flag (x = y)::s)
  | 0x15::r, x::s => block d r (flag (x = 0)::s)
  | 0x1c::r, x::y::s => block d r ((y >>> x)::s)
  | 0x34::r, s => block d r (d.value::s)
  | 0x35::r, x::s => block d r (d.load x::s)
  | 0x36::r, s => block d r (d.size::s)
  | 0x56::_, pc::s => .edge pc s
  | 0x57::r, pc::x::s => if x = 0 then block d r s else .edge pc s
  | 0x5b::r, s => block d r s
  | 0x5f::r, s => block d r (0::s)
  | 0x60::v::r, s => block d r (v::s)
  | 0x61::u::v::r, s => block d r ((u*256+v)::s)
  | 0x63::a::b::c::v::r, s => block d r ((((a*256+b)*256+c)*256+v)::s)
  | 0x6f::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::0x60::_::0x52::r, s => block d r s
  | 0x74::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::0x60::_::0x52::r, s => block d r s
  | 0x7f::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::0x60::_::0x52::r, s => block d r s
  | 0x80::r, x::s => block d r (x::x::s)
  | 0x81::r, x::y::s => block d r (y::x::y::s)
  | 0xfd::_, 0::0::_ => .revert
  | _, _ => .invalid

def emit (fail : Nat) : Test → List Nat
  | .noValue => [0x34,0x60,fail,0x57]
  | .atLeast n => [0x60,n,0x36,0x10,0x60,fail,0x57]
  | .unsigned off bits => [0x60,off,0x35,0x60,bits,0x1c,0x60,fail,0x57]
  | .signed128 off => [0x60,off,0x35,0x80,0x60,15,0x0b,0x14,0x15,0x60,fail,0x57]

theorem sext_eq (x : Nat) :
    sext x = x ↔ x < 2^127 ∨ (2^256 - 2^127 ≤ x ∧ x < 2^256) := by
  unfold sext
  dsimp
  split <;> omega

theorem oneTest (d : Input) (fail : Nat) (t : Test) (r s : List Nat) :
    block d (emit fail t ++ r) s =
      if accepts d t then block d r s else .edge fail s := by
  cases t with
  | noValue =>
    change (if d.value = 0 then block d r s else .edge fail s) = _
    simp [accepts]
  | atLeast n =>
    change (if flag (d.size < n) = 0 then block d r s else .edge fail s) = _
    by_cases h : d.size < n <;> simp [accepts,flag, Nat.not_le.mpr, Nat.le_of_not_lt, *]
  | unsigned off bits =>
    change (if d.load off >>> bits = 0 then block d r s else .edge fail s) = _
    simp [accepts,Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff]
  | signed128 off =>
    change (if flag (flag (sext (d.load off) = d.load off) = 0) = 0 then
              block d r s else .edge fail s) = _
    by_cases h : sext (d.load off) = d.load off <;> simp only [accepts, decide_eq_true_eq, ← sext_eq] <;> simp [flag,h]

theorem allTests (d : Input) (fail : Nat) (ts : List Test) (s : List Nat) :
    block d (ts.flatMap (emit fail)) s =
      if ts.all (accepts d) then .next s else .edge fail s := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.flatMap_cons, oneTest, ih]
    cases h : accepts d t <;> simp [h]

def pairCode (m : Method) : List Nat :=
  [0x80,0x63,m.sel/16777216,m.sel/65536%256,m.sel/256%256,m.sel%256,0x14,
   0x61,m.guardPC/256,m.guardPC%256,0x57]

def bucket (ms : List Method) (width : Nat) : List Nat :=
  0x5b :: (ms.flatMap pairCode ++ (0x5f::0x80::0xfd::List.replicate (width-(4+11*ms.length)) 0))

theorem search (d : Input) (ms : List Method) (pad : List Nat) :
    block d (ms.flatMap pairCode ++ (0x5f::0x80::0xfd::pad)) [d.sig] =
    match ms.find? (fun m => d.sig == m.sel) with
    | none => .revert
    | some m => .edge m.guardPC [d.sig] := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [List.flatMap_cons, List.append_assoc]
    change (if flag ((((m.sel/16777216*256+m.sel/65536%256)*256+
            m.sel/256%256)*256+m.sel%256) = d.sig) = 0 then
            block d (ms.flatMap pairCode ++ (0x5f::0x80::0xfd::pad)) [d.sig]
            else .edge (m.guardPC/256*256+m.guardPC%256) [d.sig]) = _
    have e : ((m.sel/16777216*256+m.sel/65536%256)*256+
            m.sel/256%256)*256+m.sel%256 = m.sel := by omega
    have g : m.guardPC/256*256+m.guardPC%256 = m.guardPC := by omega
    rw [e,g,ih,List.find?_cons]
    cases h : d.sig == m.sel
    · have hn := ne_of_beq_false h
      simp [flag, Ne.symm hn]
    · have he := eq_of_beq h
      simp [flag, he]

abbrev Image := List (Nat × List Nat)
def fetch (im : Image) (pc : Nat) := (im.lookup pc).getD [0xfe]

def run (im : Image) (d : Input) : Nat → Nat → List Nat → Result
  | 0, _, _ => .invalid
  | n+1, pc, s =>
    let code := fetch im pc
    match block d code s with
    | .edge dest st => run im d n dest st
    | .revert => .revert
    | .next st => .enter (pc + code.length) st
    | .invalid => .invalid

structure Plan where
  base : Nat
  stride : Nat
  modulus : Nat
  mix : Nat → Nat
  recv : Option Nat
  ms : List Method

def Plan.fail (p : Plan) := p.base-4
def Plan.slot (p : Plan) (s : Nat) := p.mix s % p.modulus
def Plan.dest (p : Plan) (i : Nat) := (p.base + (p.stride*i)%M)%M
def Plan.members (p : Plan) (j : Nat) := p.ms.filter fun m => p.slot m.sel == j
def Plan.jump (p : Plan) (d : Input) : Exit :=
  .edge (p.dest (p.slot d.sig)) [d.sig]
def Plan.head (p : Plan) (d : Input) : Exit :=
  match p.recv with
  | none => p.jump d
  | some pc => if flag (d.size = 0) = 0 then p.jump d else .edge pc []

def guardCode (p : Plan) (m : Method) := 0x5b :: (tests m).flatMap (emit p.fail)
def validTable (im : Image) (p : Plan) : Bool :=
  (List.range p.modulus).all fun i =>
    fetch im (p.dest i) == bucket (p.members i) p.stride
def validChecks (im : Image) (p : Plan) : Bool :=
  p.ms.all fun m =>
    fetch im m.guardPC == guardCode p m && m.body == m.guardPC + (guardCode p m).length

structure Certified (im : Image) (p : Plan) : Prop where
  positive : 0 < p.modulus
  unique : (p.ms.map Method.sel).Nodup
  bodies : (p.ms.map Method.body).Nodup
  start : ∀ d, block d (fetch im 0) [] = p.head d
  table : validTable im p = true
  checks : validChecks im p = true
  abort : fetch im p.fail = [0x5b,0x5f,0x80,0xfd]
  receiveCode : ∀ pc, p.recv = some pc → fetch im pc = [0x5b]

theorem lookup_eq (p : Plan) (s : Nat) :
    (p.members (p.slot s)).find? (fun m => s == m.sel) =
    p.ms.find? (fun m => s == m.sel) := by
  unfold Plan.members
  rw [List.find?_filter]
  congr 1
  funext m
  by_cases h : s = m.sel <;> simp [h]

theorem route {im : Image} {p : Plan} (cert : Certified im p) (d : Input) :
    run im d 3 (p.dest (p.slot d.sig)) [d.sig] = bySelector p.ms d := by
  have hj : p.slot d.sig ∈ List.range p.modulus :=
    List.mem_range.mpr (Nat.mod_lt _ cert.positive)
  have ht := eq_of_beq (List.all_eq_true.mp cert.table _ hj)
  rw [run, ht]
  have bucketStep : block d (bucket (p.members (p.slot d.sig)) p.stride) [d.sig] =
      match p.ms.find? (fun m => d.sig == m.sel) with
      | none => .revert
      | some m => .edge m.guardPC [d.sig] := by
    rw [← lookup_eq p d.sig]
    exact search d _ _
  simp only [bucketStep,bySelector]
  cases h : p.ms.find? (fun m => d.sig == m.sel) with
  | none => rfl
  | some m =>
    have ok := Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp cert.checks m (List.mem_of_find?_eq_some h))
    have hg := eq_of_beq ok.1
    have hb := eq_of_beq ok.2
    have step : block d (guardCode p m) [d.sig] =
        if (tests m).all (accepts d) then .next [d.sig] else .edge p.fail [d.sig] :=
      allTests d _ _ _
    change run im d 2 m.guardPC [d.sig] = _
    rw [run, hg]
    simp only [step, valid_eq]
    cases (tests m).all (accepts d) with
    | true => exact congrArg (fun pc => Result.enter pc [d.sig]) hb.symm
    | false =>
      change run im d 1 p.fail [d.sig] = .revert
      rw [run,cert.abort]
      rfl

theorem correct {im : Image} {p : Plan} (cert : Certified im p) (d : Input) :
    run im d 4 0 [] = spec p.ms p.recv d := by
  rw [run]
  simp only [cert.start,Plan.head,spec]
  cases hr : p.recv with
  | none => exact route cert d
  | some pc =>
    by_cases h : d.size = 0
    · simp only [flag,h,ite_true,Nat.one_ne_zero,ite_false]
      change run im d 3 pc [] = .enter (pc+1) []
      rw [run,cert.receiveCode pc hr]
      rfl
    · simp only [flag,h,ite_false,ite_true]
      exact route cert d

theorem reject {im : Image} {p : Plan} (cert : Certified im p) (d : Input)
    (h : ∀ m ∈ p.ms, d.sig ≠ m.sel ∨ valid d m = false)
    (hr : p.recv = none ∨ d.size ≠ 0) : run im d 4 0 [] = .revert := by
  rw [correct cert]
  have fail : bySelector p.ms d = .revert := by
    unfold bySelector
    cases he : p.ms.find? (fun m => d.sig == m.sel) with
    | none => rfl
    | some m =>
      have hm : (d.sig == m.sel) = true := List.find?_some (p := fun x : Method => d.sig == x.sel) he
      have hs := eq_of_beq hm
      change (if valid d m then Result.enter m.body [d.sig] else .revert) = .revert
      rw [(h m (List.mem_of_find?_eq_some he)).resolve_left (fun hn => hn hs)]
      rfl
  rcases hr with h | h
  · simpa [spec,h] using fail
  · cases he : p.recv <;> simp [spec,h,fail]

/- Extract actual bytes from the runtime. Check jump destinations by walking
   instruction boundaries from PC 0, skipping all PUSH immediates. -/
private def digit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

elab "blocksFrom" path:str spans:str : term => do
  let raw := (← IO.FS.readFile path.getString).trimAscii
  unless raw.startsWith "0x" && raw.utf8ByteSize % 2 == 0 do throwError "bad runtime"
  let s := (raw.drop 2).toString
  let mut data : Array Nat := #[]
  for i in [:s.utf8ByteSize/2] do
    let [a,b] := (String.Pos.Raw.extract s ⟨2*i⟩ ⟨2*i+2⟩).toList | throwError "invalid hex"
    let some x := digit a | throwError "invalid hex"
    let some y := digit b | throwError "invalid hex"
    data := data.push (16*x+y)
  if spans.getString == "all" then
    return Lean.toExpr ([(0,data.toList)] : Image)
  let mut pc := 0
  let mut boundaries : Std.HashSet Nat := {}
  while pc < data.size do
    boundaries := boundaries.insert pc
    let op := data[pc]!
    pc := pc + 1 + (if 96 ≤ op && op ≤ 127 then op-95 else 0)
  boundaries := boundaries.insert pc
  let mut out : Image := []
  for span in spans.getString.splitOn " " do
    let [p,n] := span.splitOn ":" | throwError "bad interval"
    let some i := p.toNat? | throwError "bad offset"
    let some len := n.toNat? | throwError "bad length"
    unless len > 0 && i+len ≤ data.size && boundaries.contains i &&
           boundaries.contains (i+len) && (i == 0 || data[i]! == 0x5b) do
      throwError "invalid block at {span}"
    out := (i,(data.extract i (i+len)).toList)::out
  return Lean.toExpr out.reverse

#print axioms correct
#print axioms reject
end Dispatch

import Hence.Core.Spec.Meaning
import Hence.EVM.Keccak
import Hence.EVM.Storage

/-! How values of a specification travel in calldata, return data, errors and
logs. This file is part of the statement of every certificate.

Only static types are described. `Spec.static` rejects the rest, so a package
with a dynamic argument or result cannot be certified by this version. -/
namespace Hence.Core.Abi
open EVM Spec

def Wire.static : Wire → Bool
  | .string => false
  | _ => true

def Wire.words : Wire → Nat
  | .pair => 2
  | _ => 1

def words (slots : List Slot) : Nat := ((flat slots).map fun s => Wire.words s.wire).sum

/-- Calldata words in order, after the selector. -/
def head (data : Bytes) (n : Nat) : List Nat :=
  (List.range n).map fun i => read 32 (data.drop (4+32*i))

/-- Groups the two words of a pair. Every other word is one value. -/
def values : List Slot → List Nat → List Nat
  | s :: ss, w :: ws =>
    match s.wire, ws with
    | .pair, l :: ws => (w*modulus+l) :: values ss ws
    | _, ws => w :: values ss ws
  | _, _ => []

/-- The method selected by the first four bytes. -/
def target (p : Core.Spec) (data : Bytes) : Option Method :=
  if data.length < 4 then none else
  p.methods.find? (fun m => methodID m.canonical = read 4 data)

/-- Surplus calldata is ignored, as by every Solidity contract. -/
def input (p : Core.Spec) (data : Bytes) : Spec.Input :=
  if data = [] then .plain else
  match target p data with
  | none => .invalid
  | some m =>
    if data.length < 4+32*words m.inputs then .invalid
    else .method m.canonical (values (flat m.inputs) (head data (words m.inputs)))

def encode (slots : List Slot) (vs : List Nat) : Bytes :=
  ((flat slots).zip vs).flatMap fun (s,v) => write (32*Wire.words s.wire) v

def utf8 (s : String) : Bytes := s.toUTF8.toList

/-- `Error(string)`, the form every client understands. -/
def message (s : String) : Bytes :=
  let bs := utf8 s
  write 4 0x08c379a0 ++ write 32 32 ++ write 32 bs.length ++ bs ++
    List.replicate ((32-bs.length%32)%32) 0

def failure (p : Core.Spec) : Failure → Bytes
  | .empty => []
  | .text m => message m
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
    ⟨self,keccak (utf8 e.canonical) :: (es.filter (·.1.2)).map (·.2),
      (es.filter (!·.1.2)).flatMap fun ((s,_),v) => write (32*Wire.words s.wire) v⟩
  | none => ⟨self,[],[]⟩

/-- The outputs of a method, known from its signature. -/
def outputs (p : Core.Spec) : Spec.Input → List Slot
  | .method sig _ => ((p.methods.find? (·.canonical == sig)).map (·.outputs)).getD []
  | _ => []

def Slot.static (s : Slot) : Bool := Wire.static s.wire

/-- An indexed argument must fit one topic. -/
def Event.static (e : Event) : Bool :=
  e.inputs.all fun (s,indexed) => Slot.static s && (!indexed || (s.count.isNone && s.wire != .pair))

/-- Everything this version can state, and selectors that tell methods apart. -/
def static (p : Core.Spec) : Bool :=
  p.methods.all (fun m => m.inputs.all Slot.static && m.outputs.all Slot.static) &&
  p.creation.inputs.all Slot.static && p.errors.all (·.inputs.all Slot.static) &&
  p.events.all Event.static &&
  decide (p.methods.map fun m => methodID m.canonical).Nodup &&
  decide (p.methods.map (·.canonical)).Nodup

end Hence.Core.Abi

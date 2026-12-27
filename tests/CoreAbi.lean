import Hence.Core.Sound.Calls
import Hence.Core.Exec.Answer
import Hence.Core.Spec.Source

/-! The encoding of the model against `abi.encode` of solc 0.8.36. Each list has the words that the
compiler returned for the same values. The letters of a text run through the alphabet again and again. -/
namespace Hence.Core.Abi.Tests
open Spec EVM

def letters (n : Nat) : List Nat := (List.range n).map fun i => 97 + i%26
def named (n : Nat) : Slot := ⟨"",.text n,.string,none⟩
def words (ws : List Nat) : Bytes := ws.flatMap (write 32)
def one (n : Nat) : Bytes := encode [named n] [pack (letters n)]

example : one 0 = words [0x20,0] := by native_decide
example : one 1 = words [0x20,1,
    0x6100000000000000000000000000000000000000000000000000000000000000] := by native_decide
example : one 31 = words [0x20,31,
    0x6162636465666768696a6b6c6d6e6f707172737475767778797a616263646500] := by native_decide
example : one 32 = words [0x20,32,
    0x6162636465666768696a6b6c6d6e6f707172737475767778797a616263646566] := by native_decide
example : one 33 = words [0x20,33,
    0x6162636465666768696a6b6c6d6e6f707172737475767778797a616263646566,
    0x6700000000000000000000000000000000000000000000000000000000000000] := by native_decide

/-- A number, a text, an array of two numbers, another text and a flag. -/
example : encode [⟨"",.uint,.uint 256,none⟩,named 33,⟨"",.uint,.uint 256,some 2⟩,named 1,⟨"",.bool,.bool,none⟩]
    [7,pack (letters 33),1,2,pack (letters 1),1] = words [7,0xc0,1,2,0x120,1,0x21,
      0x6162636465666768696a6b6c6d6e6f707172737475767778797a616263646566,
      0x6700000000000000000000000000000000000000000000000000000000000000,1,
      0x6100000000000000000000000000000000000000000000000000000000000000] := by native_decide

/-! Other lengths and other fillings are different answers. -/
example : one 31 ≠ words [0x20,32,
    0x6162636465666768696a6b6c6d6e6f707172737475767778797a616263646500] := by native_decide
example : one 31 ≠ words [0x20,31,
    0x6162636465666768696a6b6c6d6e6f707172737475767778797a616263646501] := by native_decide

/-! ### Texts among the arguments

The limits are those of `abi.decode` in solc. A position counts from the first byte behind the selector. -/

/-- What the arguments of these types mean, or nothing where the specification rejects them. -/
def taken (slots : List Slot) (args : Bytes) : Option (List Nat) :=
  let ws := head (List.replicate 4 0 ++ args) (Abi.words slots)
  if args.length < 32*Abi.words slots ∨ lies slots args ws = false then none else some (received slots args ws)
def abc : Nat := 0x6162630000000000000000000000000000000000000000000000000000000000

example : taken [named 3] (words [0x20,3,abc]) = some [pack (letters 3)] := by native_decide
example : taken [named 0] (words [0x20,0]) = some [0] := by native_decide
/-- The padding means nothing, and it may be missing. -/
example : taken [named 3] (words [0x20,3,abc+0xff]) = some [pack (letters 3)] := by native_decide
example : taken [named 3] (words [0x20,3] ++ [0x61,0x62,0x63]) = some [pack (letters 3)] := by native_decide
/-- A length that reaches behind the end by one byte, and one that wraps around. -/
example : taken [named 3] (words [0x20,3] ++ [0x61,0x62]) = none := by native_decide
example : taken [named 3] (words [0x20,2^256-32,abc]) = none := by native_decide
/-- The length has to be there, and a position from 2^64 on is refused. -/
example : taken [named 3] (words [0x20]) = none := by native_decide
example : taken [named 3] (words [0x20] ++ List.replicate 31 0) = none := by native_decide
example : taken [named 3] (words [2^64,3,abc]) = none := by native_decide
example : taken [named 3] (words [2^256-32,3,abc]) = none := by native_decide
/-- Gaps, another order and shared bytes are fine. A position may even point to the head. -/
example : taken [named 3] (words [0x40,7,3,abc]) = some [pack (letters 3)] := by native_decide
example : taken [named 3,named 1] (words [0x80,0x40,1,abc,3,abc]) = some [pack (letters 3),pack (letters 1)] := by
  native_decide
example : taken [named 3,named 3] (words [0x40,0x40,3,abc]) = some [pack (letters 3),pack (letters 3)] := by native_decide
example : taken [named 32] (words [0]) = some [0] := by native_decide
/-- A text that is too long is read as it is. It lies outside of its type, for which the specification reverts. -/
example : taken [named 2] (words [0x20,3,abc]) = some [pack (letters 3)] ∧ Spec.accepts [named 2] [pack (letters 3)] = false ∧
    Spec.accepts [named 3] [pack (letters 3)] = true := by native_decide

/-- An array of texts would have positions of its own. -/
example : Slot.static (named 3) = false ∧ Slot.taken (named 3) = true ∧ Slot.sent (named 3) = true ∧
    Slot.taken {named 3 with count := some 2} = false ∧ Slot.sent {named 3 with count := some 2} = false := by decide

/-! The reason of a failure: an error with arguments, the word `invalid`, and an error that the source names `invalid`. -/
def failing (reason : String) : String :=
  "contract T {\n  error Bad(n: UInt)\n  error invalid()\n  external f(n: UInt) {\n    require n > 0 else " ++ reason ++ "\n  }\n}"
def reasonOf (reason : String) : Option String :=
  (Core.Spec.parse (failing reason)).toOption.bind fun p => p.methods.head?.bind fun m => match m.body with
    | .step _ _ (.require _ (.error name args)) _ => some s!"{name} with {args.length}"
    | .step _ _ (.require _ .invalid) _ => some "INVALID"
    | .step _ _ (.require _ (.text t)) _ => some t
    | _ => none

example : reasonOf "Bad(n)" = some "Bad with 1" := by native_decide
example : reasonOf "invalid" = some "INVALID" := by native_decide
example : reasonOf "invalid()" = some "invalid with 0" := by native_decide
example : reasonOf "\"too small\"" = some "too small" := by native_decide

/-! ### Calldata of old code

A source for code that exists already can say `decodes short`, `decodes wide` or both, see `Spec.Decoding`. -/

def setter (d : Spec.Decoding) : Core.Spec :=
  {name := "T", creation := {name := "constructor", body := .stop}, decoding := d,
   methods := [{name := "set", inputs := [⟨"to",.address,.address,none⟩,⟨"on",.bool,.bool,none⟩], body := .stop}]}
def called (ws : List Nat) : Bytes := write 4 (methodID "set(address,bool)") ++ words ws

example : (Core.Spec.parse "contract T {\n  decodes short wide\n  external set(to: address) { }\n}").toOption.map (·.decoding) =
    some {short := true, created := true, wide := true, answers := true} := by native_decide
example : (Core.Spec.parse "contract T {\n  decodes wide\n  external set(to: address) { }\n}").toOption.map (·.decoding) =
    some {wide := true, answers := true} := by native_decide
example : (Core.Spec.parse "contract T {\n  external set(to: address) { }\n}").toOption.map (·.decoding) = some {} := by native_decide
example : (Core.Spec.parse "contract T {\n  decodes\n  external set(to: address) { }\n}").toOption = none := by native_decide
example : (Core.Spec.parse "contract T {\n  decodes short\n  decodes wide\n  external set(to: address) { }\n}").toOption = none := by
  native_decide
example : (Core.Spec.parse "contract T {\n  decodes short short\n  external set(to: address) { }\n}").toOption = none := by
  native_decide
example : (Core.Spec.parse "contract T {\n  decodes wide short\n  external set(to: address) { }\n}").toOption.map (·.decoding) =
    some {short := true, created := true, wide := true, answers := true} := by native_decide

/-- Only the constructor, as in newer versions of Vyper. A constructor in the next line does not belong to the word. -/
example : (Core.Spec.parse "contract T {\n  decodes short constructor\n  constructor(n: uint256) { }\n}").toOption.map (·.decoding) =
    some {created := true} := by native_decide
example : (Core.Spec.parse "contract T {\n  decodes short constructor wide\n  constructor(n: uint256) { }\n}").toOption.map (·.decoding) =
    some {created := true, wide := true, answers := true} := by native_decide
example : (Core.Spec.parse "contract T {\n  decodes short\n  constructor(n: uint256) { }\n}").toOption.map (·.decoding) =
    some {short := true, created := true} := by native_decide
example : (Core.Spec.parse "contract T {\n  decodes short constructor short\n  constructor(n: uint256) { }\n}").toOption = none := by
  native_decide
example : input (setter {created := true}) (called [5]) = .invalid := by native_decide

/-- Only the answers of other contracts, as in Vyper 0.2. -/
example : (Core.Spec.parse "contract T {\n  decodes wide answers short\n  external set(to: address) { }\n}").toOption.map (·.decoding) =
    some {short := true, created := true, answers := true} := by native_decide
example : (Core.Spec.parse "contract T {\n  decodes wide answers wide\n  external set(to: address) { }\n}").toOption = none := by
  native_decide
example : (Core.Spec.parse "contract T {\n  decodes answers\n  external set(to: address) { }\n}").toOption = none := by native_decide
example : input (setter {answers := true}) (called [2^200+5,7]) = .method "set(address,bool)" [2^200+5,7] := by native_decide

/-- What a caller makes of an answer. With the word a flag that is not 0 is true and an address has 160 bits. An answer
that is too short, or none at all from an address without code, is a failure with any word. -/
def told (wide : Bool) (wire : Spec.Wire) (ty : Spec.Ty) (data : Bytes) (code : Bytes := [0]) : Spec.Reply :=
  reply code (.call 1 0 ⟨"ask",[],[⟨"",ty,wire,none⟩],true,false,wide⟩ [] .abi) (.returned data)
example : told false .bool .bool (words [2]) = .returned [2] ∧ told true .bool .bool (words [2]) = .returned [1] ∧
    told true .bool .bool (words [0]) = .returned [0] := by native_decide
example : told false .address .address (words [2^200+5]) = .returned [2^200+5] ∧
    told true .address .address (words [2^200+5]) = .returned [5] := by native_decide
example : told true .ack .bool [] = .returned [1] ∧ told true .ack .bool (words [2]) = .returned [1] ∧
    told true .ack .bool [] [] = .failed [] := by native_decide
example : told true .bool .bool (words [2]).dropLast = .failed [] ∧ told true .bool .bool [] = .failed [] := by native_decide

/-- Without a word a call is refused if a byte of its arguments is missing, and a value goes on as it is. -/
example : input (setter {}) (called [5]) = .invalid := by native_decide
example : input (setter {}) (called [2^200+5,7]) = .method "set(address,bool)" [2^200+5,7] := by native_decide
/-- Missing bytes count as zeros. -/
example : input (setter {short := true}) (called [5]) = .method "set(address,bool)" [5,0] := by native_decide
example : input (setter {short := true}) (called [5,1]).dropLast = .method "set(address,bool)" [5,0] := by native_decide
example : input (setter {short := true}) (called [2^200+5,7]) = .method "set(address,bool)" [2^200+5,7] := by native_decide
/-- A value is cut to its wire: an address to 160 bits, and a flag that is not 0 is true. -/
example : input (setter {wide := true}) (called [2^200+5,7]) = .method "set(address,bool)" [5,1] := by native_decide
example : input (setter {wide := true}) (called [5]) = .invalid := by native_decide
example : input (setter {short := true, wide := true}) (called [2^200+5]) = .method "set(address,bool)" [5,0] := by native_decide
/-- Calls without the selector of a method stay as they are. -/
example : input (setter {short := true}) (write 4 (methodID "set(address,bool)")).dropLast = .invalid := by native_decide
example : input (setter {short := true}) [] = .plain := by native_decide
/-! A send can name the gas that the code passes, as `transfer` of Solidity does. Only such amounts are exceptions of `Fed`. -/
def payout (tail : String) : String :=
  "contract P {\n  constructor() payable {}\n  external pay(to: address) {\n    send(to, 1)" ++ tail ++ "\n  }\n}"

example : (Core.Spec.parse (payout " with 2300 gas")).toOption.map (·.caps) = some [2300] := by native_decide
example : (Core.Spec.parse (payout "")).toOption.map (·.caps) = some [] := by native_decide
example : (Core.Spec.parse (payout " with gas")).toOption.map (·.caps) = none := by native_decide
example : (Core.Spec.parse (payout " with 2300")).toOption.map (·.caps) = none := by native_decide
example : (Core.Spec.parse (payout " with 2300 gas with 0 gas")).toOption.map (·.caps) = none := by native_decide

/-! Two slots are alike if both take exactly what the same wire carries. A narrower type on the same wire is not alike,
and neither are two texts of different lengths. -/
example : Slot.like ⟨"",.uint,.uint 256,none⟩ ⟨"",.word 256,.uint 256,none⟩ = true := by decide
example : Slot.like ⟨"",.word 128,.uint 256,none⟩ ⟨"",.uint,.uint 256,none⟩ = false := by decide
example : Slot.like ⟨"",.uint,.uint 256,none⟩ ⟨"",.word 128,.uint 256,none⟩ = false := by decide
example : Slot.like ⟨"",.uint,.uint 256,none⟩ ⟨"",.uint,.uint 128,none⟩ = false := by decide
example : Slot.like ⟨"",.index 3,.uint 256,none⟩ ⟨"",.uint,.uint 256,none⟩ = false := by decide
example : Slot.like (named 31) (named 64) = false := by decide

end Hence.Core.Abi.Tests

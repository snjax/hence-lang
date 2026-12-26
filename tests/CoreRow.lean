import Hence.Core.Exec.Build

/-! An entry of a table that stands in the code, read with a key of the input, is one word and one path. -/
open Hence.Core.Exec

/-- `require x < 3`, then the word at `54 + 33*x` in the code, with the product written in this order. -/
def reads (product : List UInt8) : Code :=
  let head : List UInt8 := [0x60,4,0x35, 0x80,0x60,2,0x10, 0x60,31,0x57] ++ product ++ [0x60,55,0x01, 0x60,32,0x90,0x5f,0x39,
    0x60,32,0x5f,0xf3]
  let head := head ++ List.replicate (31-head.length) 0 ++ [0x5b,0x5f,0x5f,0xfd]
  let table := (List.replicate 3 ((0x7f : UInt8) :: List.replicate 32 0)).flatten
  .ofHoles (head ++ List.replicate (54-head.length) 0 ++ table) [(55,32),(88,32),(121,32)]

/-- The ends of all paths. -/
def ends (c : Code) : Option (List Nat) := (exec c 60 {}).toOption.map (·.map (·.state.pc))

def product : List UInt8 := [0x60,33,0x02]
#guard (ends (reads product)).map (·.length) = some 2
#guard (ends (reads [0x60,33,0x90,0x02])).map (·.length) = some 2

-- One of the three words is no place of the constructor, so each has a path of its own.
#guard (ends {reads product with holes := [(55,32),(121,32)]}).map (·.length) = some 4
-- The places are too narrow for the word that is read.
#guard (ends {reads product with holes := [(55,20),(88,20),(121,20)]}).map (·.length) = some 4

open Hence.Core in
/-- A package whose only field in the code is a word of the string `name`. -/
def stringWord (part : Piece) : Package :=
  {spec := {name := "S", creation := {name := "constructor", body := .stop}}, runtime := [], layout := {entries := []},
   places := [], gas := [], idle := 0, holes := [{start := 1, field := "name", part}]}

-- A word of a long string is no field of the code, so no creation is accepted with it. The whole entry may stand there.
#guard !(stringWord .long).codeOnly
#guard (stringWord .whole).codeOnly

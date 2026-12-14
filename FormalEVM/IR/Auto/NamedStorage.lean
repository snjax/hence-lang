/-! One declaration per consecutive word. Expansion only defines the ordered
names and the encoding. The independent kernel proofs still check uniqueness,
the bytecode's actual offsets and the public projections. -/
syntax "named_storage " ident "," ident "(" ident ":" term ")" " := " "[" (str " => " term),* "]" : command

macro_rules
  | `(named_storage $names:ident, $encode:ident ($a:ident : $σ:term) := [$[$field:str => $read:term],*]) =>
    `(section
        def $names : List String := [$[$field],*]
        def $encode ($a : $σ) : List Nat := [$[$read],*]
      end)

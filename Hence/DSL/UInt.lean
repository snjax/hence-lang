/-! Proof-carrying arithmetic for transparent Lean helpers imported into Fixed.
    Proof arguments have no runtime representation. -/
namespace Hence.DSL.UInt

abbrev subExact (x y : Nat) (_ : y ≤ x) : Nat := x - y
abbrev divFloor (x y : Nat) (_ : 0 < y) : Nat := x / y
abbrev remainder (x y : Nat) (_ : 0 < y) : Nat := x % y

end Hence.DSL.UInt

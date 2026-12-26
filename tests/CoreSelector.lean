import Hence.Core.Exec.Package

/-! How compilers choose the method. All of them have to end in the word that the executor compares with a selector: otherwise
no test is decided, and each method is followed through all the others. -/
open Hence.Core.Exec

private def first : W := .word .data 0

-- Solidity since 0.5 and Vyper
example : W.mkBin .shr (.lit 224) first = selectorWord := by decide
-- Solidity 0.4 divides, and masks what is left
example : W.mkBin .div first (.lit (2^224)) = selectorWord := by decide
example : W.mkBin .and (W.mkBin .div first (.lit (2^224))) (.lit 0xffffffff) = selectorWord := by decide
example : W.mkBin .and (.lit 0xffffffff) (W.mkBin .div first (.lit (2^224))) = selectorWord := by decide
-- An address behind twelve bytes
example : W.mkBin .and (W.mkBin .shr (.lit 96) first) (.lit (2^160-1)) = .bin .shr (.lit 96) first := by decide

-- Another number is no shift, and a mask that is too narrow or has a hole stays
example : W.mkBin .div first (.lit (2^224+1)) = .bin .div first (.lit (2^224+1)) := by decide
example : W.mkBin .div first (.lit 0) = .bin .div first (.lit 0) := by decide
example : W.mkBin .and (.lit 0x7fffffff) selectorWord = .bin .and (.lit 0x7fffffff) selectorWord := by decide
example : W.mkBin .and (.lit 0xfffffffe) selectorWord = .bin .and (.lit 0xfffffffe) selectorWord := by decide
example : W.mkBin .and (.lit 0) selectorWord = .bin .and (.lit 0) selectorWord := by decide
-- A word that is no part of the input keeps its form
example : W.mkBin .div (.caller) (.lit (2^224)) = .bin .div .caller (.lit (2^224)) := by decide

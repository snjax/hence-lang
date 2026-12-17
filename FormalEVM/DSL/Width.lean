namespace FormalEVM.DSL

/-- Width in bits for a canonical Solidity unsigned type used in a fits guard. -/
def unsignedWidth? (ty : String) : Option Nat := do
  let bytes ← (List.range' 1 32).find? (fun n => ty == s!"uint{8*n}")
  return 8 * bytes

end FormalEVM.DSL

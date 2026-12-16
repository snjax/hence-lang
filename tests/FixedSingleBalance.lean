import FormalEVM.DSL.Fixed.Balances

open FormalEVM DSL.Fixed DSL.Fixed.Concise

contract InitialSupply (s, msg) {
  state supply : Nat
  state balances : Nat[address]
  state limits : Nat[address, address]
  invariant sumsTo s.balances s.supply
  constructor(initial : uint256) =>
    return { supply := initial, balances := singleBalance msg.sender initial }
  view balanceOf(owner : address) : uint256 => s.balances owner
}

#guard match InitialSupply.init.init ⟨8, 9, 0⟩ [100] with
  | .done s => s.supply == 100 && s.balances 8 == 100 && s.balances 9 == 0 && s.limits 8 9 == 0
  | _ => false

-- A field can still have the same name as the helper.
contract Gift (book, frame) {
  state singleBalance : Nat[address]
  constructor() => return { singleBalance := singleBalance frame.sender 7 }
  view balanceOf(owner : address) : uint256 => book.singleBalance owner
}

#guard match Gift.init.init ⟨9, 8, 0⟩ [] with
  | .done book => book.singleBalance 9 == 7 && book.singleBalance 8 == 0
  | _ => false

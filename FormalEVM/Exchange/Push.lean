/-! Jump operand width and gas are shared by price and liquidity blocks. -/
namespace FormalEVM.Exchange.Price

def size (dest : Nat) := if dest = 0 then 0 else if dest < 256 then 1 else 2
def pushFee (dest : Nat) := if dest = 0 then 2 else 3

end FormalEVM.Exchange.Price

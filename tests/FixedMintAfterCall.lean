import FormalEVM.DSL.Fixed.Balances
import FormalEVM.DSL.Fixed.Peer
open FormalEVM DSL.Fixed DSL.Fixed.Concise DSL.Fixed.Peer

/- Check an external pull and both storage updates against the compiled bytes.
   python3 -B scripts/fem.py build tests/FixedMintAfterCall.lean .work/MintAfterCall --engine fixed --trust native
   The certificate must cover both writes on success and rollback on a rejected reply. -/
interface Asset {
  external transferFrom(address, address, uint256) : bool
}

contract FixedMintAfterCall (s, msg) {
  state token : address
  state total : Nat
  state balances : Nat[address]
  invariant sumsTo s.balances s.total

  constructor(asset : address) => return { token := asset }
  external mint(n : uint256) => do
    requireTrue s.token Asset.transferFrom(msg.sender, msg.self, n)
    update s { balances[msg.sender] += n, total += n }
}

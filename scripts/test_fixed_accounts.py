"""Compile and replay address getters over symbolic Ledger slots."""
import argparse
from dataclasses import replace
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

import fixed_accounts as accounts

SHARES = """import FormalEVM.DSL.Fixed.Syntax
open FormalEVM DSL.Fixed
namespace Shares
structure State where
  balance : Nat → Nat := fun _ => 0
  total : Nat := 0
def methods : List (Endpoint State) := api (s, _msg) {
  view balanceOf(owner : address) : uint256 => s.balance owner
  view totalSupply() : uint256 => s.total
}
end Shares
"""


def rejects(model, files, obligation):
    try:
        accounts.check(model, files)
    except SystemExit as exc:
        if "Certificate.lean:" not in str(exc) or obligation not in str(exc):
            raise
        print(f"Rejected invalid {obligation}")
    else:
        raise AssertionError(f"accepted invalid {obligation}")


def anvil(runtime):
    """Read actual nonempty storage. Swapping code is a test fixture only."""
    import ledger
    root = accounts.verify.ROOT
    sys.path.insert(0, str(root / "bench"))
    from run import chain, word, toolchain

    toolchain.activate()
    raw = accounts.fixed._lake("env", "lean", "--run", "scripts/Ledger.lean",
                               str(root / "examples/ledgers/Credits.fem"))
    plan, book = ledger.assemble(json.loads(raw))
    with chain.anvil() as rpc:
        alice, bob = rpc.call("eth_accounts")[:2]
        tx = {"from": alice, "gas": hex(2_000_000)}
        receipt = rpc.send(dict(tx, data="0x" + ledger.creation(plan, book).hex()))
        assert receipt["status"] == "0x1"
        tx["to"] = receipt["contractAddress"]
        pay = rpc.keccak(b"pay(address,uint256)")[:10]
        last = (1 << 160) - 1
        for dest, amount in [(int(bob, 16), 37), (last, 6)]:
            call = dict(tx, data=pay + word(dest).hex() + word(amount).hex())
            assert rpc.send(call)["status"] == "0x1"

        def reads():
            for owner, amount in [(int(alice, 16), 999957), (int(bob, 16), 37), (last, 6), (0, 0)]:
                data = "0x70a08231" + word(owner).hex()
                assert rpc.query(dict(tx, data=data)) == (True, "0x" + word(amount).hex())
            assert rpc.query(dict(tx, data="0x18160ddd")) == (True, "0x" + word(1_000_000).hex())

        reads()
        # No constructor or proxy migration is claimed by this runtime profile.
        rpc.call("anvil_setCode", tx["to"], "0x" + runtime.hex())
        assert rpc.call("eth_getCode", tx["to"], "latest") == "0x" + runtime.hex()
        reads()
        prefix = "0x70a08231"
        for data in ["0x", "0xffffffff", prefix + "00" * 31, prefix + word(last + 1).hex()]:
            assert rpc.query(dict(tx, data=data)) == (False, "0x")
        assert rpc.query(dict(tx, data="0x18160ddd", value="0x1")) == (False, "0x")
        assert rpc.query(dict(tx, data=prefix + word(last).hex() + "dead")) == (True, "0x" + word(6).hex())
        print("Fixed and Ledger agree on transferred shares, including the highest address")


def run(folder, prebuilt, live):
    if not prebuilt:
        modules = ("FormalEVM.Proof.Ledger.Json",) if live else ()
        accounts.fixed._lake("build", *accounts.MODULES, *modules)
    path = folder / "Shares.lean"
    path.write_text(SHARES)
    model = accounts.source(path)
    methods, getters, abi = accounts.infer(model)
    assert methods == {"balanceOf": (0x70A08231, 1, True), "totalSupply": (0x18160DDD, 0, True)}
    files = accounts.emit(methods, getters, abi)
    print(f"Verified {accounts.check(model, files)} bytes of local getter code")
    if live:
        anvil(bytes.fromhex(files["runtime.hex"]))

    # Regenerate traces too, to test the slot proof independently of byte matching.
    shifted = accounts.fixed.Getters(tuple(replace(row, slot=3) if row.count is not None else row
                                           for row in getters.rows))
    rejects(model, accounts.emit(methods, shifted, abi), "Surface.semantics")
    path.write_text(SHARES.replace("s.balance owner", "s.balance 0"))
    rejects(accounts.source(path), files, "Accounts.endpoint columns")

    # Method names, order, column names and State layout are not hard-coded.
    path.write_text("""import FormalEVM.DSL.Fixed.Syntax
open FormalEVM DSL.Fixed
namespace Shares
structure State where
  supply : Nat
  units : Nat → Nat
def methods : List (Endpoint State) := api (s, _msg) {
  view shares() : uint256 => s.supply
  view creditsOf(owner : address) : uint256 => s.units owner
}
end Shares
""")
    renamed = accounts.source(path, total="supply", balance="units")
    size = accounts.check(renamed, accounts.emit(*accounts.infer(renamed)))
    print(f"Verified {size} bytes after reordering and renaming getters")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prebuilt", action="store_true")
    parser.add_argument("--anvil", action="store_true", help="read a populated Ledger in an ephemeral node")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        run(Path(tmp), args.prebuilt, args.anvil)

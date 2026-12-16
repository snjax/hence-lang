"""Local updates and linked token calls share storage with an address table."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from allowance_fixture import ROOT, chain, encode, word
from fixed_token_fixture import TokenFixture
from test_fixed_funding import bound_transaction, check_trace
from test_fixed_views import priced

ABI = {"mint(uint256)": ("nonpayable", []), "handoff(address)": ("nonpayable", []),
       "balanceOf(address)": ("view", ["uint256"]), "admin()": ("view", ["address"])}
GIVE = "give(address,uint256)"


def exercise(folder, gas, abi=ABI):
    frames = {m["signature"]: m["frame"] for m in gas["methods"]}
    with chain.anvil() as rpc:
        f = TokenFixture(rpc, folder, abi)
        vault = f.install(f.deployer, f.token)
        owner, successor = rpc.call("eth_accounts")[1:3]
        f.fund(owner, 100)
        f.approve(owner, vault, 100)

        def call(sender, method, args, *, output=None, ok=True):
            data = f.tags[method.partition("(")[0]] + encode(args)
            tx = bound_transaction(sender, vault, data, frames[method])
            assert rpc.query(tx) == (ok, "0x" if output is None else "0x" + word(output))
            if ok:
                check_trace(rpc, method, tx, frames[method], int(method == "mint(uint256)"))
            if abi[method][0] == "nonpayable":
                assert rpc.send(tx)["status"] == hex(int(ok))

        call(owner, "mint(uint256)", [73])
        call(owner, "handoff(address)", [owner], ok=False)
        call(f.deployer, "handoff(address)", [2**160], ok=False)
        call(owner, "admin()", [], output=f.deployer)
        call(f.deployer, "handoff(address)", [successor])
        call(f.deployer, "handoff(address)", [owner], ok=False)
        call(owner, "balanceOf(address)", [owner], output=73)
        call(owner, "mint(uint256)", [27])
        call(owner, "balanceOf(address)", [owner], output=100)
        call(owner, "admin()", [], output=successor)
        call(successor, "handoff(address)", [owner])
        call(owner, "admin()", [], output=owner)
        if GIVE in abi:
            call(owner, GIVE, [owner, 100], output=1)
            call(owner, GIVE, [successor, 101], ok=False)
            call(owner, GIVE, [successor, 100], output=1)
            call(owner, "balanceOf(address)", [owner], output=0)
            call(owner, "balanceOf(address)", [successor], output=100)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions are required")
    parser = argparse.ArgumentParser()
    parser.add_argument("--anvil", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        package = Path(tmp) / "Vault"
        source = ROOT / "tests/FixedVaultAdmin.lean"
        gas = priced("build", source, package, set(ABI), "native")
        if args.anvil:
            exercise(package, gas)
        # Two different reply shapes in the same local group. Only the
        # indexed transfer emits a return word and pays the memory charge.
        mixed = Path(tmp) / "MixedVault.lean"
        anchor = "  external handoff("
        program = source.read_text().replace("contract FixedVaultAdmin", "contract MixedVault")
        assert program.count(anchor) == 1
        mixed.write_text(program.replace(anchor, """  external give(to : address, n : uint256) : bool =>
    update s { balances[to] += n, balances[msg.sender] -= n }

""" + anchor))
        abi = ABI | {GIVE: ("nonpayable", ["bool"])}
        package = Path(tmp) / "Mixed"
        costs = priced("build", mixed, package, set(abi), "native")
        if args.anvil:
            exercise(package, costs, abi)

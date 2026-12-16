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


def exercise(folder, gas):
    frames = {m["signature"]: m["frame"] for m in gas["methods"]}
    with chain.anvil() as rpc:
        f = TokenFixture(rpc, folder, ABI)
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
            if output is None:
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

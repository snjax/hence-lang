"""Replay address and scalar bounds at exact entry gas with a linked ERC-20."""
from pathlib import Path
from tempfile import TemporaryDirectory

from allowance_fixture import ROOT, chain, encode, word
from fixed_token_fixture import TokenFixture
from test_fixed_funding import bound_transaction, check_trace
from test_fixed_token_gas import plans
from test_fixed_views import priced


def exercise(folder, gas):
    abi = {"mint(uint256)": ("nonpayable", []), "burn(uint256)": ("nonpayable", []),
           "balanceOf(address)": ("view", ["uint256"]), "totalSupply()": ("view", ["uint256"])}
    frames = {m["signature"]: m["frame"] for m in gas["methods"]}
    assert set(frames) == set(abi)
    with chain.anvil() as rpc:
        f = TokenFixture(rpc, folder, abi)
        vault = f.install(f.deployer, f.token)
        owner = rpc.call("eth_accounts")[1]
        f.fund(owner, 100)
        f.approve(owner, vault, 100)

        def invoke(signature, args, value=None):
            limit = frames[signature]
            data = f.tags[signature.partition("(")[0]] + encode(args)
            tx = bound_transaction(owner, vault, data, limit)
            assert rpc.query(tx) == (True, "0x" if value is None else "0x" + word(value))
            check_trace(rpc, signature, tx, limit, int(value is None))
            if value is None:
                assert rpc.send(tx)["status"] == "0x1"

        invoke("mint(uint256)", [73])
        invoke("balanceOf(address)", [owner], 73)
        for k in (0, 2**160 - 1):
            invoke("balanceOf(address)", [k], 0)
        invoke("totalSupply()", [], 73)
        for k in (2**160, 2**256 - 1):
            bound = frames["balanceOf(address)"]
            tx = bound_transaction(owner, vault, f.tags["balanceOf"] + word(k), bound)
            assert rpc.query(tx) == (False, "0x")
            steps = rpc.call("debug_traceCall", tx, "latest", {})["structLogs"]
            assert int(str(steps[0]["gas"]), 0) == bound and steps[-1]["op"] == "REVERT"
        invoke("burn(uint256)", [73])
        invoke("balanceOf(address)", [owner], 0)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions are required")
    with TemporaryDirectory() as tmp:
        folder = Path(tmp) / "Vault"
        src = ROOT / "examples/fixed/AssetVault.lean"
        methods = {"balanceOf(address)", "totalSupply()", "mint(uint256)", "burn(uint256)"}
        gas = priced("build", src, folder, methods, "native")
        plans(src, folder, gas)
        exercise(folder, gas)

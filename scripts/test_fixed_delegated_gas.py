"""Test a mixed pair price table on final bytecode at its certified frame bound."""
from pathlib import Path
from tempfile import TemporaryDirectory

from allowance_fixture import ROOT, chain, create, encode, hexfile, word
from fixed_gas import decode_revert
from test_fixed_delegated_guards import guarded_source
from test_fixed_funding import bound_transaction
from test_fixed_views import priced


def exercise(package, report):
    methods = {m["signature"].partition("(")[0]: m for m in report["methods"]}
    assert "FormalEVM.FixedGas.pairActions" in report["basis"]["tables"]
    assert "pair update" in report["scope"]["errors"]
    with chain.anvil() as rpc:
        owner, spender, dst = rpc.call("eth_accounts")[:3]
        token = create(rpc, owner, hexfile(package / "runtime.hex"),
                       hexfile(package / "creation.hex") + bytes.fromhex(word(12)))

        def call(name, sender, values, error=None):
            m = methods[name]
            tx = bound_transaction(sender, token, m["selector"] + encode(values), m["frame"])
            trace = rpc.call("debug_traceCall", tx, "latest", {"disableStorage": True})
            steps = trace["structLogs"]
            assert int(str(steps[0]["gas"]), 0) == m["frame"]
            if error is None:
                assert steps[-1]["op"] == "RETURN" and rpc.query(tx) == (True, "0x" + word(1))
                assert rpc.send(tx)["status"] == "0x1"
            else:
                assert steps[-1]["op"] == "REVERT"
                raw = bytes.fromhex(trace["returnValue"].removeprefix("0x"))
                assert decode_revert(report, raw) == error

        # The same table contains plain approval and a guarded delegated transfer.
        call("transferFrom", spender, [owner, dst, 16],
             ("Denied(address,uint256,uint256)", [int(spender, 16), 0, 16]))
        call("approve", owner, [spender, 20])
        call("transferFrom", spender, [owner, dst, 16],
             ("Insufficient(address,uint256,uint256)", [int(owner, 16), 12, 16]))
        call("transferFrom", spender, [owner, dst, 9])


if __name__ == "__main__":
    with TemporaryDirectory() as temp:
        source, package = Path(temp) / "Token.lean", Path(temp) / "Token"
        token = (ROOT / "examples/fixed/Token.lean").read_text()
        source.write_text(guarded_source(token, "balances", "limits", "balances[owner]"))
        wanted = {"approve(address,uint256)", "transferFrom(address,address,uint256)",
                  "allowance(address,address)", "balanceOf(address)", "totalSupply()", "transfer(address,uint256)"}
        exercise(package, priced("build", source, package, wanted, "native"))
        print("Checked approval, delegated debit and both exact typed denials at the certified gas cap.")

"""Replay the pre-cache and current call schedules with Lean and Anvil (Cancun).

    python3 -B scripts/test_fixed_call_batches.py
"""
from contextlib import redirect_stdout
from io import StringIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from allowance_fixture import ROOT, chain, encode, word
from backend import fixed_sends
from fixed_fixture import fixed_builds
import fixed_gas
import fixed_token_gas
from fixed_token_fixture import TokenFixture
from test_fixed_funding import bound_transaction
from test_fixed_views import compiler, priced


SPLIT = "split(address,address,uint256,uint256)"
ABI = {"stored()": ("view", ["uint256"]), SPLIT: ("nonpayable", [])}
# User-defined interface, different storage slot, repeated destination and
# amount. The third call must still see the token effects of both earlier ones.
PAYROLL = """import FormalEVM.DSL.Fixed.Contract
import FormalEVM.DSL.Fixed.Peer
open FormalEVM DSL.Fixed DSL.Fixed.Concise DSL.Fixed.Peer

interface Asset {
  external transferFrom(address, address, uint256) : bool
}

contract Payroll (s, msg) {
  state last, token : Nat
  invariant s.token < 2^160
  constructor(asset : address) => return {token := asset}
  view stored() : uint256 => s.last
  external split(first : address, second : address, a : uint256, b : uint256) => do
    requireTrue s.token Asset.transferFrom(msg.sender, first, a)
    requireTrue s.token Asset.transferFrom(msg.sender, second, b)
    requireTrue s.token Asset.transferFrom(msg.sender, first, b)
    update s { last = b }
}
"""


def measure(package, bound, n):
    with chain.anvil() as rpc:
        f = TokenFixture(rpc, package, ABI)
        payer, left, right = rpc.call("eth_accounts")[1:4]
        deploy = rpc.send(dict(f.base, data="0x"+f.init.hex()+word(f.token)))
        client = deploy["contractAddress"]
        assert deploy["status"] == "0x1" and rpc.call("eth_getCode", client, "latest") == "0x"+f.runtime.hex()
        f.fund(payer, 100)
        f.approve(payer, client, 50)
        data = f.tags["split"] + encode((left, right, 3, 4))
        tx = bound_transaction(payer, client, data, bound)
        trace = rpc.call("debug_traceCall", tx, "latest", {"disableStorage": True, "disableMemory": True})
        frames = [x for x in trace["structLogs"] if x["depth"] == 1]
        ops = [x["op"] for x in frames]
        assert not trace["failed"] and ops[-1] == "STOP" and ops.count("CALL") == n
        assert int(str(frames[0]["gas"]), 0) == bound
        receipt = rpc.send(tx)
        assert receipt["status"] == "0x1" and chain.logs(receipt) == [
            f.event("Transfer", payer, dst, amount) for dst, amount in [(left, 3), (right, 4), (left, 4)][:n]]
        assert rpc.query({**f.base, "to": client, "data": f.tags["stored"]}) == (True, "0x"+word(4))
        return (len(f.runtime), int(deploy["gasUsed"], 16), bound, int(receipt["gasUsed"], 16),
                ops.count("SLOAD"), ops.count("CALLDATALOAD"))


def compare(source, folder, n, expected_calls=None):
    old, new = folder / (source.stem + ".old"), folder / source.stem
    with patch.object(fixed_sends, "repeated", return_value=False):
        files = compiler.generate_package("build", source, old, None, source.read_text(),
                                          expected_calls=expected_calls)
        old.mkdir()
        for name, content in files.items():
            (old / name).write_text(content)
    old_gas = priced("verify", source, old, set(ABI))
    stream = StringIO()
    with redirect_stdout(stream):
        compiler.run("build", source, new, gas=True, expected_calls=expected_calls)
    new_gas = priced("verify", source, new, set(ABI))
    assert new_gas == json.loads(stream.getvalue().splitlines()[-1])["gas"]
    assert (new / "assumptions.json").read_bytes() == (old / "assumptions.json").read_bytes()
    for gas in (old_gas, new_gas):
        method = gas["methods"][1]
        assert method["prediction"] == "PredictedMoves"
        assert method["requests"] == ["transferFrom(address,address,uint256)"] * n
    before = measure(old, old_gas["methods"][1]["frame"], n)
    after = measure(new, new_gas["methods"][1]["frame"], n)
    print(source.stem, "(runtime, deploy, frame bound, tx gas, SLOAD, CALLDATALOAD)", before, "->", after)
    assert before[4] == n and after[4] == 1 and all(a < b for a, b in zip(after, before, strict=True))
    calls = compiler.propose(compiler.prelude(source), source.stem)[6]
    plan = tuple(map(fixed_sends.Send.parse, calls))
    estimated = fixed_sends.batch_savings(plan, inline=bool(expected_calls))
    assert before[3] - after[3] == estimated["split"]


if __name__ == "__main__":
    with fixed_builds(*fixed_gas.modules(False), fixed_token_gas.MODULE), TemporaryDirectory() as tmp:
        folder = Path(tmp)
        compare(ROOT / "examples/fixed/BatchPay.lean", folder, 2)
        src = folder / "Payroll.lean"
        src.write_text(PAYROLL)
        compare(src, folder, 3, expected_calls=10000)

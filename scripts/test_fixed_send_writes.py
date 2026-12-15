"""Replay multi-field post-call writes, including deliberately miscompiled bytes."""
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory

import fixed_views as compiler
from fixed_fixture import fixed_builds
from test_fixed_sends import check_direct, reject

# One direct call, a gap in the storage layout, and two copies of one input.
RECORD = """import FormalEVM.DSL.Fixed.Contract
import FormalEVM.DSL.Fixed.Send
open FormalEVM DSL.Fixed DSL.Fixed.Concise

contract RecordPayment (s, msg) {
  state ticket, token, amount, copyOfAmount : Nat
  invariant s.token < 2^160
  constructor(asset : address) => return {token := asset}
  external collect(n : uint256, id : uint256) => do
    transferFrom s.token msg.sender msg.self n
    update s { copyOfAmount = n, amount = n, ticket = id }
}
"""

# The guarded transfer sequence must publish its values only after both replies.
SPLIT = """import FormalEVM.DSL.Fixed.Contract
import FormalEVM.DSL.Fixed.Send
open FormalEVM DSL.Fixed DSL.Fixed.Concise

contract RecordSplit (s, msg) {
  state token, recipient, manager, amount : Nat
  invariant s.token < 2^160
  constructor(asset : address) => return {token := asset, manager := msg.sender}
  external split(left : address, right : address, a : uint256, b : uint256) => do
    require (msg.sender = s.manager)
    transferFrom s.token msg.sender left a
    transferFrom s.token msg.sender right b
    update s { amount = b, recipient = right }
}
"""


def build(folder, name, program, writes):
    src, package = folder / (name + ".lean"), folder / name
    src.write_text(program)
    files = compiler.run("build", src, package, "native")
    call, = json.loads(files["assumptions.json"])["calls"]
    assert call["writes"] == writes
    if "following" not in call:
        check_direct(files)
    else:
        assert len(call["following"]) == 1
    return src, package


def exercise(rpc, package, batch):
    """Check publication order and rollback with a real token on Cancun."""
    from fixed_token_fixture import TokenFixture
    from allowance_fixture import encode
    from scenario import word

    signature = "split(address,address,uint256,uint256)" if batch else "collect(uint256,uint256)"
    f = TokenFixture(rpc, package, {signature: ("nonpayable", [])})
    payer = f.deployer
    client = f.install(payer, f.token)
    left, right = rpc.call("eth_accounts")[1:3]
    f.approve(payer, client, 100)

    def call(args, transfers):
        data = f.tags["split" if batch else "collect"] + encode(args)
        tx = dict(f.base, to=client, data=data)
        trace = rpc.call("debug_traceCall", tx, "latest", {"disableStorage": True, "disableMemory": True})
        ops = [row["op"] for row in trace["structLogs"] if row["depth"] == 1 and
               row["op"] in ("CALL", "SSTORE", "TSTORE")]
        calls = 2 if batch else 1
        assert ops == ["TSTORE"] + ["CALL"] * calls + (
            ["SSTORE"] * (2 if batch else 3) + ["TSTORE"] if transfers else [])
        logs = [f.event("Transfer", payer, dst, n) for dst, n in transfers]
        assert len(f.send(payer, client, data, ok=bool(transfers), logs=logs)) == calls

    def state():
        values = [f.token, right, payer, 3] if batch else [29, f.token, 7, 7]
        rpc.check([
            *(("eth_getStorageAt", [client, hex(i), "latest"], "0x"+word(v))
              for i, v in enumerate(values)),
            ("eth_call", [{"to": f.token, "data": f.tags["allowance"]+encode((payer, client))},
                          "latest"], "0x"+word(90 if batch else 93)),
        ], "all post-call fields and token allowance")

    call([left, right, 7, 3] if batch else [7, 29],
         [(left, 7), (right, 3)] if batch else [(client, 7)])
    state()
    # In the batch, the first transfer succeeds and the second exceeds allowance.
    call([right, left, 4, 87] if batch else [94, 30], [])
    state()
    print(f"{package.name} Cancun OK: publish only after all CALLs and roll back on failure")


def main():
    with fixed_builds(), TemporaryDirectory() as tmp:
        folder = Path(tmp)
        direct, record = build(folder, "RecordPayment", RECORD,
                               [[0, "arg1"], [2, "arg0"], [3, "arg0"]])
        batch, split = build(folder, "RecordSplit", SPLIT, [[1, "arg1"], [3, "arg3"]])
        if os.environ.get("FIXED_ANVIL") == "1":
            from allowance_fixture import chain
            with chain.anvil() as rpc:
                exercise(rpc, record, False)
                exercise(rpc, split, True)
        # Keep the first store and all calls intact. Both mutations compile and
        # satisfy the ABI widths. Only a comparison with the DSL should reject.
        reject(direct, folder / "wrongSource", "collect",
               writes=[[0, "arg1"], [2, "arg0"], [3, "arg1"]])
        reject(batch, folder / "wrongSlot", "split", writes=[[1, "arg1"], [2, "arg3"]])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions are required")
    main()

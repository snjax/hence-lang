"""Compare checked-topic scheduling against the previous snapshot layout."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import fixed_views as compiler
from fixed_fixture import fixed_builds

SOURCE = """import FormalEVM.DSL.Fixed.Contract
open FormalEVM DSL.Fixed DSL.Fixed.Concise

contract Timelock (s, msg) {
  state manager : address
  state eta, quota, beneficiary, id : Nat
  event Queued(indexed uint256, uint256, indexed address, indexed uint256)
  constructor() => return {manager := msg.sender}
  view readyAt() : uint256 => s.eta
  external queue(to : address, key : uint256, amount : uint256) => do
    require (msg.sender = s.manager ∧ s.eta = 0)
    require (amount ≤ 1000000)
    let atTime ← checked (msg.time + 7200)
    update s { eta = atTime, quota = amount, beneficiary = to, id = key }
      emit Queued(atTime, amount, to, key)
}
"""


def measure(rpc, folder):
    from allowance_fixture import encode, hexfile, word
    owner, dst = rpc.call("eth_accounts")[:2]
    tx = dict(gas=hex(700000), **{"from": owner})
    receipt = rpc.send(dict(tx, data="0x" + hexfile(folder / "creation.hex").hex()))
    assert receipt["status"] == "0x1"
    dep = int(receipt["gasUsed"], 16)
    target = receipt["contractAddress"]
    assert rpc.call("eth_getCode", target, "latest") == "0x"+hexfile(folder / "runtime.hex").hex()
    tag = rpc.keccak(b"queue(address,uint256,uint256)")[:10]

    def send(n, sender=owner):
        return rpc.send(dict(tx, to=target, data=tag + encode((dst, 19, n)), **{"from": sender}))

    invalid = [send(300, dst), send(1000001)]
    receipt = send(300)
    assert receipt["status"] == "0x1"
    ok = int(receipt["gasUsed"], 16)
    eta = int(rpc.call("eth_getBlockByNumber", receipt["blockNumber"], False)["timestamp"], 16)+7200
    log, = receipt["logs"]
    assert log["topics"] == [rpc.keccak(b"Queued(uint256,uint256,address,uint256)"),
                             "0x"+word(eta), "0x"+word(dst), "0x"+word(19)]
    assert log["data"] == "0x"+word(300)
    invalid.append(send(301))
    assert all(r["status"] == "0x0" and not r["logs"] for r in invalid)
    for i, value in enumerate([owner, eta, 300, dst, 19]):
        assert rpc.call("eth_getStorageAt", target, hex(i), "latest") == "0x"+word(value)
    return (dep, ok, *(int(r["gasUsed"], 16) for r in invalid))


def check_plans(src):
    plan, getters, changes, methods, *_ = compiler.propose(compiler.prelude(src), src.stem)
    options = dict(getters=getters, methods=methods, order=list(methods), creation_plan=plan)
    compile_runtime = compiler.fixed_update_image.compile_runtime
    with patch.object(compiler.fixed_updates, "staged_event", return_value=None):
        previous = compile_runtime(changes, **options)
    current = compile_runtime(changes, **options)
    assert len(current.code) < len(previous.code)
    assert compile_runtime(changes, **options, match_code=previous.code) == previous
    assert compile_runtime(changes, **options, match_code=current.code) == current
    # A repeated source reuses a snapshot. An overwritten slot needs the
    # pre-state and must also keep the simultaneous assignment schedule.
    row = changes.rows["queue"]
    assert "SWAP2" in compiler.fixed_updates.staged_event(row, "@reject JUMPI")
    for value in (row["writes"][1][1], ["slot", row["writes"][0][0]]):
        row["writes"][-1][1] = value
        row["logs"][0]["args"][-1][1] = value
        assert compiler.fixed_updates.staged_event(row, "@reject JUMPI") is None
    return current.code


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--anvil", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions are required")
    with fixed_builds(mixed=False), TemporaryDirectory() as tmp:
        root = Path(tmp)
        src = root / "Timelock.lean"
        src.write_text(SOURCE)
        current, previous = root / "current", root / "previous"
        compiler.run("build", src, current, "native")
        assert check_plans(src) == bytes.fromhex((current / "runtime.hex").read_text())
        if args.anvil:
            from allowance_fixture import chain
            with patch.object(compiler.fixed_updates, "staged_event", return_value=None):
                compiler.run("build", src, previous, "native")
            with chain.anvil() as rpc:
                before, after = measure(rpc, previous), measure(rpc, current)
                assert all(y <= x for x, y in zip(before, after))
                print(f"Deploy, queue, sender, limit, duplicate gas {before} -> {after}")


if __name__ == "__main__":
    main()

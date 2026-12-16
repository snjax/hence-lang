"""Compare an existing RemoteQuotes package with solc, Solar and Lithe on one Cancun Anvil.

    python3 -B bench/remote_quotes.py .work/Quotes

The binaries are pinned by bench/toolchain.py. No Lean build or certificate
verification here. Solc and Solar compile the same checked Yul in Solidity.
Solc metadata and its CBOR trailer are disabled.
Lithe implements the same bounds, empty reverts and strict one-word response.
Constructor suffix handling is probed and reported separately. The gas rows
use only the exact constructor encoding, excluding peer deployment and funding.
All clients are read-only with a fresh cold transaction per priced call.
Lithe places the transient guard in slot 2 after both storage fields. The
other builds use slot 0. Traces check each key and the absence of writes.
Solc legacy/viaIR and Solar gas/size target Cancun at 1, 200, 10,000 and
1,000,000 runs each. Solar code generation is experimental. Lithe targets
Prague. Its unmodified output is tested only on these Cancun paths. Profiles
sharing both images share a measurement.
"""
import argparse
from contextlib import redirect_stdout
import hashlib
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from count_cache import deploy
from fixed_profile import SOURCES
from run import chain, check_gas_schedule, hexfile, isolated, toolchain
from scenario import word
from fixed_token_fixture import check_call, encode
from test_remote_quote_evm import exercise, quote

ROOT = toolchain.ROOT
RESERVE, BALANCE = 997, 1_000_003
INPUTS = (1, 10_001, BALANCE - 1)


def images(package):
    """Group only byte-identical creation/runtime pairs across optimizer profiles."""
    init, code = (hexfile(package / f"{k}.hex") for k in ("creation", "runtime"))
    yield ["fixed"], init, code, json.loads((package / "abi.json").read_bytes())
    groups = {}
    pending = []
    for label, (init, code, _) in toolchain.builds("RemoteQuotes", SOURCES, check_abi=pending.append):
        abi, = pending
        pending.clear()
        pair = bytes.fromhex(init), bytes.fromhex(code)
        labels, first = groups.setdefault(pair, ([], abi))
        assert first == abi
        labels.append(label)
    assert len({label for labels, _ in groups.values() for label in labels}) == 17
    for (init, code), (labels, abi) in groups.items():
        yield labels, init, code, abi


def controls(rpc, init, code, abi):
    # Replay the same ABI, checked arithmetic and malformed reply tests for each image.
    with TemporaryDirectory() as tmp, isolated(rpc), redirect_stdout(sys.stderr):
        folder = Path(tmp)
        (folder / "creation.hex").write_text(init.hex())
        (folder / "runtime.hex").write_text(code.hex())
        (folder / "abi.json").write_text(json.dumps(abi))
        exercise(rpc, folder, 997)


def measure(rpc, base, token, init, code, guard_slot):
    args = bytes.fromhex(encode((token, RESERVE)))
    client, paid = deploy(rpc, base, init + args, code)
    for suffix, value in ((args[:-1], 0), (b"\x01"+args[1:], 0), (args, 1)):
        tx = dict(base, data="0x"+(init + suffix).hex(), value=hex(value))
        assert rpc.query(tx) == (False, "0x")
    extra = rpc.query(dict(base, data="0x"+(init + args + b"\xff").hex()))
    assert extra in ((True, "0x"+code.hex()), (False, "0x"))
    data = "0xa9059cbb"+encode((client, BALANCE))
    assert rpc.send(dict(base, to=token, data=data))["status"] == "0x1"
    user = rpc.call("eth_accounts")[1]
    gas, child_gas = {}, set()
    for method in ("quoteIn", "quoteOut"):
        tag = rpc.keccak(f"{method}(uint256)".encode())[:10]
        for n in INPUTS:
            want = quote(method, RESERVE, n, BALANCE, 997)
            assert want is not None
            data = tag + word(n)
            tx = {**base, "to": client, "data": data, "from": user}
            steps = rpc.call("debug_traceCall", tx, "latest", {"disableStorage": True, "disableMemory": True})
            receipt = rpc.send(tx)
            assert receipt["status"] == "0x1" and not receipt["logs"], receipt
            txid = receipt["transactionHash"]
            tree = rpc.call("debug_traceTransaction", txid, {"tracer": "callTracer"})
            child, = check_call(tree, "CALL", user, client, data, "0x"+word(want))
            assert not check_call(child, "STATICCALL", client, token,
                                  "0x70a08231"+word(client), "0x"+word(BALANCE))
            child_gas.add(int(child["gasUsed"], 16))
            ops = [s for s in steps["structLogs"] if s["depth"] == 1 and
                   s["op"] in ("TLOAD", "TSTORE", "SSTORE", "STATICCALL")]
            assert [s["op"] for s in ops] == ["TLOAD", "STATICCALL"], ops
            assert int(ops[0]["stack"][-1], 16) == guard_slot
            gas[f"{method}({n})"] = int(receipt["gasUsed"], 16)
    peer_gas, = child_gas
    return dict(client=client, guardSlot=guard_slot, peerGas=peer_gas,
                acceptsExtraConstructorByte=extra[0], initBytes=len(init),
                initSha256=hashlib.sha256(init).hexdigest(), runtimeBytes=len(code),
                runtimeSha256=hashlib.sha256(code).hexdigest(),
                deploy=paid, calls=gas, callsTotal=sum(gas.values()), total=paid+sum(gas.values()))


def compare(package):
    builds = list(images(package))
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        base = {"from": rpc.call("eth_accounts")[0], "gas": hex(1_000_000)}
        tx = dict(base, data="0x"+hexfile(ROOT / "backend/token.creation.hex").hex())
        minted = rpc.send(tx)
        token = minted["contractAddress"]
        assert minted["status"] == "0x1"
        peer = hexfile(ROOT / "backend/token.runtime.hex")
        assert rpc.call("eth_getCode", token, "latest") == "0x"+peer.hex()
        rows = []
        for labels, init, code, abi in builds:
            controls(rpc, init, code, abi)
            with isolated(rpc):
                guard_slot, = {2 if name == "lithe/prague" else 0 for name in labels}
                rows.append(dict(profiles=labels, **measure(rpc, base, token, init, code, guard_slot)))
        assert len({r["peerGas"] for r in rows}) == 1
        assert len({r["client"] for r in rows}) == 1
        return dict(solc=toolchain.TOOLS["solc"][0], solar=toolchain.TOOLS["solar"][0],
                    lithe=toolchain.TOOLS["lithe"][0], litheTarget="prague", anvil=rpc.call("web3_clientVersion"),
                    fork="cancun", gas="receipt.gasUsed including intrinsic", solcMetadata=False,
                    reserve=RESERVE, balance=BALANCE, fee=997, token=token,
                    tokenRuntimeSha256=hashlib.sha256(peer).hexdigest(), rows=rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path)
    parser.add_argument("--tools", type=Path, default=toolchain.BIN,
                        help="directory of pinned solc, solar, lithe and anvil")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions are required")
    toolchain.BIN = args.tools.resolve()
    toolchain.activate()
    print(json.dumps(compare(args.package), indent=2))

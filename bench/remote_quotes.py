"""Compare an existing RemoteQuotes package and checked Solidity on one Cancun Anvil.

    python3 -B bench/remote_quotes.py .work/Quotes

Uses the solc and Anvil binaries pinned by bench/toolchain.py. No Lean build
or certificate verification here. Solidity uses hand-optimized checked Yul,
empty reverts and the same one-word STATICCALL and transient read guard.
Constructor suffix handling is probed and reported separately. The gas rows
use only the exact constructor encoding, excluding peer deployment and funding.
The client is read-only. Both images read transient slot zero on entry, and
neither sets a lock. A fresh transaction starts cold for every priced call.
The eight solc profiles use legacy/viaIR with optimization runs of 1, 200,
10,000 and 1,000,000. Profiles sharing both images share a measurement.
"""
import argparse
from contextlib import redirect_stdout
import hashlib
import json
import os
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
    for via in (False, True):
        for runs in (1, 200, 10_000, 1_000_000):
            abi = []
            settings = {
                "evmVersion": "cancun", "viaIR": via,
                "metadata": {"appendCBOR": False, "bytecodeHash": "none"},
                "optimizer": {"enabled": True, "runs": runs},
                "outputSelection": {"*": {"*": [
                    "abi", "evm.bytecode.object", "evm.deployedBytecode.object", "evm.methodIdentifiers"]}},
            }
            init, code, _ = toolchain.compile_json("solc", "RemoteQuotes", settings, SOURCES,
                                                   check_abi=abi.extend)
            pair = bytes.fromhex(init), bytes.fromhex(code)
            labels, first = groups.setdefault(pair, ([], abi))
            assert first == abi
            labels.append(f"solc/{'viaIR' if via else 'legacy'}/{runs}")
    for (init, code), (labels, abi) in groups.items():
        yield labels, init, code, abi


def controls(rpc, init, code, abi):
    # Replay the same ABI, checked arithmetic and malformed reply tests for both compilers.
    with TemporaryDirectory() as tmp, isolated(rpc), redirect_stdout(sys.stderr):
        folder = Path(tmp)
        (folder / "creation.hex").write_text(init.hex())
        (folder / "runtime.hex").write_text(code.hex())
        (folder / "abi.json").write_text(json.dumps(abi))
        exercise(rpc, folder, 997)


def measure(rpc, base, token, init, code):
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
    gas = {}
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
            ops = [s for s in steps["structLogs"] if s["depth"] == 1 and
                   s["op"] in ("TLOAD", "TSTORE", "SSTORE", "STATICCALL")]
            assert [s["op"] for s in ops] == ["TLOAD", "STATICCALL"], ops
            assert int(ops[0]["stack"][-1], 16) == 0
            gas[f"{method}({n})"] = int(receipt["gasUsed"], 16)
    return dict(client=client, acceptsExtraConstructorByte=extra[0], initBytes=len(init),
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
                rows.append(dict(profiles=labels, **measure(rpc, base, token, init, code)))
        assert len({r["client"] for r in rows}) == 1
        return dict(solc=toolchain.TOOLS["solc"][0], anvil=rpc.call("web3_clientVersion"),
                    fork="cancun", gas="receipt.gasUsed including intrinsic", metadata=False,
                    reserve=RESERVE, balance=BALANCE, fee=997, token=token,
                    tokenRuntimeSha256=hashlib.sha256(peer).hexdigest(), rows=rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path)
    parser.add_argument("--tools", type=Path, default=toolchain.BIN, help="directory of pinned solc and anvil")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions are required")
    toolchain.BIN = args.tools.resolve()
    for name in ("solc", "anvil"):
        toolchain.verify(toolchain.BIN / name, toolchain.TOOLS[name][1])
    os.environ["PATH"] = str(toolchain.BIN) + os.pathsep + os.environ["PATH"]
    print(json.dumps(compare(args.package), indent=2))

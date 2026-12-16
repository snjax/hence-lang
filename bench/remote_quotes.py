"""Compare a RemoteQuotes or ReserveQuotes package with solc, Solar and Lithe on one Cancun Anvil.

    python3 -B bench/remote_quotes.py .work/Quotes
    python3 -B bench/remote_quotes.py .work/ReserveQuotes --contract ReserveQuotes

The binaries are pinned by bench/toolchain.py. No Lean build or certificate
verification here. Solc and Solar compile the same checked Yul in Solidity.
Solc metadata and its CBOR trailer are disabled.
Lithe implements the same bounds, empty reverts and strict one-word responses.
RemoteQuotes reads the second reserve. ReserveQuotes reads both reserves
in the order specified by each method. peerGas is the gas per balanceOf call.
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
from test_reserve_quotes_evm import exercise as exercise_reserves

ROOT = toolchain.ROOT
RESERVE, BALANCE = 997, 1_000_003
INPUTS = (1, 10_001, BALANCE - 1)


def images(package, contract):
    """Group only byte-identical creation/runtime pairs across optimizer profiles."""
    init, code = (hexfile(package / f"{k}.hex") for k in ("creation", "runtime"))
    yield ["fixed"], init, code, json.loads((package / "abi.json").read_bytes())
    groups = {}
    pending = []
    for label, (init, code, _) in toolchain.builds(contract, SOURCES, check_abi=pending.append):
        abi, = pending
        pending.clear()
        pair = bytes.fromhex(init), bytes.fromhex(code)
        labels, first = groups.setdefault(pair, ([], abi))
        assert first == abi
        labels.append(label)
    assert len({label for labels, _ in groups.values() for label in labels}) == 17
    for (init, code), (labels, abi) in groups.items():
        yield labels, init, code, abi


def controls(rpc, init, code, abi, dual):
    # Replay the same ABI, checked arithmetic and malformed reply tests for each image.
    with TemporaryDirectory() as tmp, isolated(rpc), redirect_stdout(sys.stderr):
        folder = Path(tmp)
        (folder / "creation.hex").write_text(init.hex())
        (folder / "runtime.hex").write_text(code.hex())
        (folder / "abi.json").write_text(json.dumps(abi))
        if dual:
            exercise_reserves(rpc, folder)
        else:
            exercise(rpc, folder, 997)


def measure(rpc, base, reserves, init, code, guard_slot):
    dual = len(reserves) == 2
    tokens = tuple(token for token, _ in reserves)
    args = bytes.fromhex(encode(tokens if dual else (*tokens, RESERVE)))
    client, paid = deploy(rpc, base, init + args, code)
    invalid = [(args[:-1], 0), (args, 1)]
    for i in range(0, 32*len(tokens), 32):
        invalid.append((args[:i] + b"\x01" + args[i+1:], 0))  # dirty address
    for suffix, value in invalid:
        tx = dict(base, data="0x"+(init + suffix).hex(), value=hex(value))
        assert rpc.query(tx) == (False, "0x")
    extra = rpc.query(dict(base, data="0x"+(init + args + b"\xff").hex()))
    assert extra in ((True, "0x"+code.hex()), (False, "0x"))
    for token, amount in reserves:
        data = "0xa9059cbb"+encode((client, amount))
        assert rpc.send(dict(base, to=token, data=data))["status"] == "0x1"
    user = rpc.call("eth_accounts")[1]
    gas, child_gas = {}, set()
    if dual:
        cases = [("sellX", "quoteIn", RESERVE, BALANCE, reserves),
                 ("sellY", "quoteIn", BALANCE, RESERVE, reserves[::-1])]
    else:
        cases = [(method, method, RESERVE, BALANCE, reserves) for method in ("quoteIn", "quoteOut")]
    for method, formula, x, y, reads in cases:
        tag = rpc.keccak(f"{method}(uint256)".encode())[:10]
        for n in INPUTS:
            want = quote(formula, x, n, y, 997)
            assert want is not None
            data = tag + word(n)
            tx = {**base, "to": client, "data": data, "from": user}
            steps = rpc.call("debug_traceCall", tx, "latest", {"disableStorage": True, "disableMemory": True})
            receipt = rpc.send(tx)
            assert receipt["status"] == "0x1" and not receipt["logs"], receipt
            txid = receipt["transactionHash"]
            tree = rpc.call("debug_traceTransaction", txid, {"tracer": "callTracer"})
            calls = check_call(tree, "CALL", user, client, data, "0x"+word(want))
            for child, (token, balance) in zip(calls, reads, strict=True):
                assert not check_call(child, "STATICCALL", client, token,
                                      "0x70a08231"+word(client), "0x"+word(balance))
                child_gas.add(int(child["gasUsed"], 16))
            ops = [s for s in steps["structLogs"] if s["depth"] == 1 and
                   s["op"] in ("TLOAD", "TSTORE", "SSTORE", "STATICCALL")]
            assert [s["op"] for s in ops] == ["TLOAD"] + ["STATICCALL"] * len(reads), ops
            assert int(ops[0]["stack"][-1], 16) == guard_slot
            gas[f"{method}({n})"] = int(receipt["gasUsed"], 16)
    peer_gas, = child_gas
    return dict(client=client, guardSlot=guard_slot, peerGas=peer_gas,
                acceptsExtraConstructorByte=extra[0], initBytes=len(init),
                initSha256=hashlib.sha256(init).hexdigest(), runtimeBytes=len(code),
                runtimeSha256=hashlib.sha256(code).hexdigest(),
                deploy=paid, calls=gas, callsTotal=sum(gas.values()), total=paid+sum(gas.values()))


def compare(package, contract="RemoteQuotes"):
    builds = list(images(package, contract))
    dual = contract == "ReserveQuotes"
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        base = {"from": rpc.call("eth_accounts")[0], "gas": hex(1_000_000)}
        tx = dict(base, data="0x"+hexfile(ROOT / "backend/token.creation.hex").hex())
        peer = hexfile(ROOT / "backend/token.runtime.hex")
        reserves = []
        for balance in ((RESERVE, BALANCE) if dual else (BALANCE,)):
            minted = rpc.send(tx)
            token = minted["contractAddress"]
            assert minted["status"] == "0x1"
            assert rpc.call("eth_getCode", token, "latest") == "0x"+peer.hex()
            reserves.append((token, balance))
        if dual:
            (coin_x, x), (coin_y, y) = reserves
            assert coin_x != coin_y
            config = dict(contract=contract, coinX=coin_x, coinY=coin_y, reserveX=x, reserveY=y, fee=997)
        else:
            (asset, balance), = reserves
            config = dict(reserve=RESERVE, balance=balance, fee=997, token=asset)
        rows = []
        for labels, init, code, abi in builds:
            controls(rpc, init, code, abi, dual)
            with isolated(rpc):
                guard_slot, = {2 if name == "lithe/prague" else 0 for name in labels}
                rows.append(dict(profiles=labels, **measure(rpc, base, reserves, init, code, guard_slot)))
        assert len({r["peerGas"] for r in rows}) == 1
        assert len({r["client"] for r in rows}) == 1
        return dict(solc=toolchain.TOOLS["solc"][0], solar=toolchain.TOOLS["solar"][0],
                    lithe=toolchain.TOOLS["lithe"][0], litheTarget="prague", anvil=rpc.call("web3_clientVersion"),
                    fork="cancun", gas="receipt.gasUsed including intrinsic", solcMetadata=False,
                    **config,
                    tokenRuntimeSha256=hashlib.sha256(peer).hexdigest(), rows=rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path)
    parser.add_argument("--contract", choices=("RemoteQuotes", "ReserveQuotes"), default="RemoteQuotes")
    parser.add_argument("--tools", type=Path, default=toolchain.BIN,
                        help="directory of pinned solc, solar, lithe and anvil")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions are required")
    toolchain.BIN = args.tools.resolve()
    toolchain.activate()
    print(json.dumps(compare(args.package, args.contract), indent=2))

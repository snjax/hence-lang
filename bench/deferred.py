"""CALL and STATICCALL on the three compiled cells, Cancun, Anvil 1.4.4.

Run python3 bench/deferred.py after building Sum, CheckedSum, Mixed into .work
and installing the pinned Anvil with python3 bench/toolchain.py. Use --artifacts
for an exported directory, --write to regenerate the table, --offline to check
its values against the code, proof literals and gas formulas without an EVM.
Proof checking itself is handled by scripts/verify_cell.py.

Each pair uses one pre-state. Send STATICCALL first, then CALL in a separate
transaction. The table reports cold child-frame gas, excluding transaction,
forwarder and account access costs. MAX means 2^256-1, '-' means empty data.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path

from audit import check_source, fields
from run import MAX, chain, check_gas_schedule, execute, hexfile, intrinsic, toolchain, word

TABLE = toolchain.HERE / "results/deferred.tsv"
LIMIT = 100_000
PROXY = "0x" + "0" * 37 + "777"
CASES = {"Sum": (MAX, 1, None), "CheckedSum": (MAX, 1, None), "Mixed": (MAX, MAX, 0, None)}
READ, UPDATE = "57de26a4", "82ab890a"


def package(name, artifacts, examples):
    folder = artifacts / name
    source = examples / ("cells" if name == "CheckedSum" else "deferred") / f"{name}.hence"
    proof = (folder / "Certificate.lean").read_text()
    check_source(name, proof, source.read_bytes())
    init, rt, fragment = [hexfile(folder / f"{stem}.hex") for stem in ("creation", "runtime", "inline")]
    for stem, code in (("init", init), ("rt", rt), ("fragment", fragment)):
        assert bytes(json.loads(fields(proof, rf"^def {stem} : Bytes := (\[[0-9, ]+\])$"))) == code
    uint = {"type": "uint256", "name": ""}
    assert json.loads((folder / "abi.json").read_text()) == [
        {"type": "function", "name": method, "stateMutability": mode, "inputs": args, "outputs": [uint]}
        for method, mode, args in (("read", "view", []), ("update", "nonpayable", [uint]))]
    layout, cert, inline, fee, peak = {
        "Sum": ("deferred", "Deferred.Certified true false", "InlineLast false", 15, 3),
        "CheckedSum": ("checked", "Tight.Certified false", "Inline", 15, 3),
        "Mixed": ("mixed", "Deferred.Certified true true", "InlineLast true", 35, 4),
    }[name]
    base = 32000 + intrinsic(init) + 2 * ((len(init) + 31) // 32)
    deploy = base + 49 + 200 * len(rt)
    assert json.loads((folder / "meter.json").read_text()) == {
        "creationFrame": 49, "creationIntrinsic": base, "deployment": deploy,
        "inlineGas": fee, "inlinePeak": peak, "layout": layout,
        "readSelector": int(READ, 16), "updateSelector": int(UPDATE, 16)}
    assert f"theorem inlined : {inline} method fragment {fee} {peak} where" in proof
    assert f"theorem certified : Proof.Cell.{cert} Examples.{name} init rt\n    {base} {deploy} {fee} :=" in proof
    assert f"(readSelector := {int(READ,16)}) (updateSelector := {int(UPDATE,16)})" in proof
    return init, rt, deploy, fee


def predict(name, x, y, static, fee):
    if y is None:
        return "return", x, x, 2100 + 61
    # Includes the 13 gas for a conditional branch. Mixed checks the division
    # before storage, then checks the addition after storage like Sum.
    cost = 2100 + 95 + fee
    if name == "Mixed" and y == 0:
        return "revert", None, x, cost
    n = y + (x // y if name == "Mixed" else x)
    if name == "CheckedSum" and n > MAX:
        return "revert", None, x, cost
    if static:
        return "staticViolation", None, x, LIMIT
    value = n & MAX
    store = 100 if x == value else 2900 if x else 20_000
    cost += store + (13 if name == "Mixed" else 0)
    if n > MAX:
        # Revert rolls back the tentative SSTORE and any associated refund.
        return "revert", None, x, cost + 5
    return "return", n, n, cost + 13


def deploy_at(rpc, tx, init, rt, deploy):
    receipt = execute(rpc, dict(tx, data="0x" + init.hex()), (True, "0x" + rt.hex()))
    addr = receipt["contractAddress"]
    assert int(receipt["gasUsed"], 16) == deploy
    assert rpc.call("eth_getCode", addr, "latest") == "0x" + rt.hex()
    return addr


def observe(rpc, tx, addr, x, y, static):
    def slot():
        return int(rpc.call("eth_getStorageAt", addr, "0x" + word(0).hex(), "latest"), 16)

    assert slot() == x
    # Copy calldata. Forward with no value or output buffer. Ignore the success
    # bit and stop so the child status (including exceptions) stays observable.
    helper = ("0x365f5f375f5f365f" + ("" if static else "5f") + "73" + addr[2:]
              + f"62{LIMIT:06x}" + ("fa" if static else "f1") + "5000")
    rpc.call("anvil_setCode", PROXY, helper)
    data = "0x" + (READ if y is None else UPDATE + word(y).hex())
    receipt = rpc.send(dict(tx, to=PROXY, data=data))
    assert receipt["status"] == "0x1" and not receipt["logs"]
    trace = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
    child, = trace["calls"]
    assert child["type"] == ("STATICCALL" if static else "CALL") and not child.get("calls")
    assert child["from"] == PROXY and child["to"] == addr and child["input"] == data
    assert int(child["gas"], 16) == LIMIT
    status = {None: "return", "execution reverted": "revert",
              "StateChangeDuringStaticCall": "staticViolation"}[child.get("error")]
    raw = child.get("output", "0x")
    assert len(raw) == (66 if status == "return" else 2)
    return status, None if raw == "0x" else int(raw, 16), slot(), int(child["gasUsed"], 16)


def label(x):
    return {None: "-", MAX: "MAX"}.get(x, str(x))


def table(args, rpc=None):
    rows = [["contract", "step", "mode", "method", "before", "exit", "output", "after",
             "frame_limit", "frame_gas", "runtime_sha256"]]
    if rpc:
        check_gas_schedule(rpc)
        assert rpc.keccak(b"read()")[2:10] == READ and rpc.keccak(b"update(uint256)")[2:10] == UPDATE
        tx = {"from": rpc.call("eth_accounts")[0], "gas": hex(500_000)}
    for name, inputs in CASES.items():
        init, rt, deploy, fee = package(name, args.artifacts, args.examples)
        if rpc:
            addr = deploy_at(rpc, tx, init, rt, deploy)
        x = 0
        for step, y in enumerate(inputs, 1):
            for static in (True, False):
                expected = predict(name, x, y, static, fee)
                result = observe(rpc, tx, addr, x, y, static) if rpc else expected
                assert result == expected, (name, step, static, result, expected)
                status, output, after, used = result
                rows.append([name, step, "STATICCALL" if static else "CALL",
                             "read()" if y is None else f"update({label(y)})", label(x), status,
                             label(output), label(after), LIMIT, used, hashlib.sha256(rt).hexdigest()])
                x = after
    return "".join("\t".join(map(str, row)) + "\n" for row in rows).encode()


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--offline", action="store_true")
    parser.add_argument("--artifacts", type=Path, default=toolchain.ROOT / ".work")
    parser.add_argument("--examples", type=Path, default=toolchain.ROOT / "examples")
    args = parser.parse_args()
    if args.offline:
        data = table(args)
    else:
        toolchain.verify(toolchain.BIN / "anvil", toolchain.TOOLS["anvil"][1])
        os.environ["PATH"] = str(toolchain.BIN) + os.pathsep + os.environ["PATH"]
        with chain.anvil() as rpc:
            data = table(args, rpc)
    if args.write:
        TABLE.write_bytes(data)
    elif TABLE.read_bytes() != data:
        raise SystemExit(f"Measurement mismatch in {TABLE}")
    print(data.decode(), end="")


if __name__ == "__main__":
    main()

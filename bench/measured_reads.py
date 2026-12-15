"""Price shared and inline mixed reads against the same ten real market calls."""
import argparse
import csv
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory

import measured_compilers as market
from backend import constructor, fixed_dispatch, fixed_sends, fixed_update_image, fixed_updates

OUT = market.RESULTS / "measured_reads"
FORECAST = 200
# Parent ops present on these two paths. This tariff deliberately fails on
# unfamiliar opcodes instead of trusting structLogs.gasCost (CALL includes
# forwarded gas, most of which can come back).
BASE = {op: gas for gas, ops in {
    0: "REVERT STOP",
    1: "JUMPDEST",
    2: "ADDRESS CALLDATASIZE CALLER CALLVALUE GAS MSIZE POP PUSH0 RETURNDATASIZE",
    3: "ADD AND CALLDATALOAD EQ GT ISZERO LT MLOAD MSTORE OR SHR SUB XOR",
    5: "DIV MUL",
    8: "JUMP",
    10: "JUMPI",
    100: "TLOAD TSTORE",
}.items() for op in ops.split()}


def local_charge(ops):
    """Price only the market frame using the executed opcodes and stack operands."""
    slots, peers = set(), set()
    words = total = 0
    for step in ops:
        op = step["op"]
        stack = step["stack"]
        if op in ("MLOAD", "MSTORE"):
            words = max(words, (int(stack[-1], 16) + 63) // 32)
        if op == "SLOAD":
            key = int(stack[-1], 16)
            total += 100 if key in slots else 2100
            slots.add(key)
        elif op in ("CALL", "STATICCALL"):
            # No value, existing token contracts, already allocated buffers.
            params = [int(x, 16) for x in stack[::-1]]
            if op == "CALL":
                assert params.pop(2) == 0
            _, target, src, size, dst, out = params[:6]
            assert max(src + size, dst + out) <= 32 * words
            total += 100 if target in peers else 2600
            peers.add(target)
        elif op.startswith(("DUP", "SWAP")) or op.startswith("PUSH") and op != "PUSH0":
            total += 3
        else:
            if op == "REVERT":
                assert int(stack[-2], 16) == 0
            total += BASE[op]
    return total + 3 * words + words**2 // 512


class PricedHistory(market.History):
    def __init__(self, rpc, init):
        super().__init__(rpc, init)
        self.charges = []

    def send(self, tx):
        if not self.market or tx.get("to") != self.market:
            return super().send(tx)
        trace = self.rpc.call("debug_traceCall", tx, "latest",
                              {"disableStorage": True, "disableMemory": True})
        ops = [s for s in trace["structLogs"] if s["depth"] == 1]
        local = local_charge(ops)
        receipt = super().send(tx)
        name, ok = self.history[-1][:2]
        assert ops[-1]["op"] == ("STOP" if ok else "REVERT")
        used = self.children[-1] if name in market.METHODS else []
        assert [s["op"] for s in ops if s["op"] in market.KINDS] == list(market.KINDS[:len(used)])
        intrinsic = market.intrinsic(bytes.fromhex(tx["data"][2:]))
        # Two clearing writes on the last two successes. tally() independently
        # checks the refund vector against the trace and mined receipts.
        refund = 4800 if ok and len(self.refunds) > 2 else 0
        assert self.cost[-1] == intrinsic + local + sum(used) - refund, (name, local, self.cost[-1])
        self.charges.append([market.KINDS[:len(used)].count("STATICCALL"), intrinsic, sum(used), refund, local])
        return receipt


def trial(root, verify, name, forecast, baseline):
    profile = str(forecast or "default")
    path = root / f"{name}-{profile}"
    source, native, abi, init, code = market.package(
        name, path, verify, "fixed", expected_calls=None if verify else forecast)
    market.surface(abi)
    assert (source, native, abi) == tuple(baseline[k] for k in ("source_sha256", "native_obligations", "abi"))
    assumptions = (path / "assumptions.json").read_bytes()
    assert market.digest(assumptions) == baseline["assumptions_sha256"]
    distinct = name == market.DISTINCT
    with market.chain.anvil() as rpc:
        market.check_gas_schedule(rpc)
        assert rpc.call("eth_blockNumber") == "0x0"
        record = PricedHistory(rpc, init)
        market.exercise(record, path)
        checks = market.controls(rpc, init, code, distinct)
    rows, costs = market.tally(record)
    fixtures = [g for h, g in zip(record.history, record.cost, strict=True) if h[0] == "fixture"]
    assert market.digest(json.dumps(record.history, sort_keys=True).encode()) == baseline["history_sha256"]
    assert (record.children, fixtures, record.refunds) == tuple(
        baseline[k] for k in ("token_call_gas", "fixture_gas", "refunds"))
    image = dict(creation_sha256=market.digest(init), runtime_sha256=market.digest(code), **checks)
    original = baseline["images"]["v00"]
    assert checks["constructor_accepts"] == original["constructor_accepts"]
    assert checks["checked_swaps"] == original["checked_swaps"]
    if forecast is None:
        assert image == original
    image.update(trust_sha256=market.digest((path / "trust.json").read_bytes()),
                 init_bytes=len(init), runtime_bytes=len(code))
    return record, rows, costs, code, init, image, json.loads(assumptions)["calls"]


def compare(root, verify, name, info, gas, totals):
    directory = market.RESULTS / ("distinct_compilers" if name == market.DISTINCT else "measured_compilers")
    baseline = json.loads((directory / "inputs.json").read_bytes())
    assert info["token"] == baseline["token"] and info["anvil"] == baseline["tools"]["anvil"]
    a, rows, old, shared, first, default, calls = trial(root, verify, name, None, baseline)
    b, same, new, direct, second, tuned, _ = trial(root, verify, name, FORECAST, baseline)
    assert a.history == b.history and rows == same
    with (directory / "gas.tsv").open() as handle:
        assert old == [int(x["v00"]) for x in csv.DictReader(handle, delimiter="\t")]

    # Reconstruct the compiler's two candidates from the verified request plan.
    plan = dict(types=["address"] * 2, bindings=[(0, "arg", 0), (1, "arg", 1)],
                distinct=[(0, 1)] if name == market.DISTINCT else [])
    for init, code in ((first, shared), (second, direct)):
        assert constructor.creation(code, **plan) == init
    premium = fixed_dispatch.deployment(direct, plan) - fixed_dispatch.deployment(shared, plan)
    assert premium == new[0] - old[0] > 0
    for call in calls:
        for step in [call, *call["following"]]:
            del step["signature"]
    methods = {method: (int(tag, 16), 2, False) for tag, method in a.names.items()}
    saved = fixed_sends.inline_read_savings(tuple(map(fixed_sends.Send.parse, calls)))
    full, = set(saved.values())
    cutoff = (premium + full - 1) // full
    for forecast, expected in ((None, shared), (cutoff - 1, shared), (cutoff, direct), (FORECAST, direct)):
        result = fixed_update_image.compile_runtime(fixed_updates.Updates([]), methods=methods,
            sends=calls, creation_plan=plan, expected_calls=forecast)
        assert result.code == expected, (name, forecast)

    for row, x, y, p, q in zip(rows[1:11], old[1:11], new[1:11], a.charges, b.charges, strict=True):
        # All reads reached in this history return valid words. The shared
        # helper falls through on its first use, saving one PUSH + JUMP.
        assert p[:-1] == q[:-1]
        reads = p[0]
        prediction = 37 * reads - (11 if reads else 0)
        if row[-1] == "ok":
            assert prediction == saved[row[0]]
        assert prediction == x - y == p[-1] - q[-1]
        gas.append([name, *row, *p, q[-1], x, y, prediction])

    gain = old[-2] - new[-2]
    count = len(a.charges)
    mix_cutoff = (premium * count + gain - 1) // gain
    totals.append([name, len(shared), len(direct), old[0], new[0], premium, *old[-4:], *new[-4:],
                   gain, cutoff, mix_cutoff, gain * FORECAST // count - premium])
    info[name] = {key: baseline[key] for key in
                  ("assumptions_sha256", "source_sha256", "native_obligations", "history_sha256")}
    info[name].update(default=default, expected_calls_200=tuned)


def measure(root, verify):
    version, sha, *_ = market.toolchain.TOOLS["anvil"]
    market.toolchain.verify(market.toolchain.BIN / "anvil", sha)
    os.environ["PATH"] = str(market.toolchain.BIN) + os.pathsep + os.environ["PATH"]
    info = dict(anvil=version, hardfork="Cancun", engine="fixed", trust="native", expected_calls=FORECAST,
                token={p: market.digest(market.hexfile(market.ROOT / f"backend/token.{p}.hex"))
                       for p in ("creation", "runtime")})
    gas = [["contract", "method", "amount", "minimum", "status", "reads", "intrinsic", "children",
            "refund", "local_default", "local_200", "receipt_default", "receipt_200", "saved"]]
    totals = [["contract", "bytes_default", "bytes_200", "deploy_default", "deploy_200", "premium",
               "success_default", "revert_default", "calls_default", "total_default",
               "success_200", "revert_200", "calls_200", "total_200", "saved_calls",
               "complete_cutoff", "mix_cutoff", "projected_net_200"]]
    for name in (market.NAME, market.DISTINCT):
        compare(root, verify, name, info, gas, totals)
    return {"gas.tsv": market.tsv(gas), "summary.tsv": market.tsv(totals),
            "inputs.json": json.dumps(info, sort_keys=True, indent=2) + "\n"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packages", type=Path, help="verify existing NAME-default and NAME-200 directories")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        parser.error("enable assertions")
    with TemporaryDirectory() as tmp:
        outputs = measure((args.packages or Path(tmp)).resolve(), bool(args.packages))
    print(outputs["summary.tsv"], end="")
    for filename, content in outputs.items():
        if args.write:
            OUT.mkdir(parents=True, exist_ok=True)
            (OUT / filename).write_text(content)
        else:
            assert (OUT / filename).read_text() == content, filename


if __name__ == "__main__":
    main()

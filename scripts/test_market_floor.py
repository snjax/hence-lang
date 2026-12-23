"""Specialize a complete Market to a first-deposit policy.

    python3 -B scripts/test_market_floor.py [--anvil] [--model]

The default checks the compiler and CLI. --model adds the full certificate,
fresh package verification and a negative replay with the original images.
Use both flags for the 173-transaction Anvil and Lean replay.
"""
import argparse
import json
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

import inventory_profile
import market_fee
import verify_market as package
from test_hence_market import hence
from test_market_trade import live_market, market

SOURCE = package.ROOT / "examples/historical"
GUARD = "msg.value >= 1000000000"
FLAGS = ("--engine", "market", "--trust", "native")


def changed(guard):
    files = package.read(SOURCE, package.SOURCES)
    actions = files["ExchangeActions.hence"]
    assert actions.count(GUARD.encode()) == 1
    files["ExchangeActions.hence"] = actions.replace(GUARD.encode(), f"msg.value {guard}".encode())
    return files


def original(name):
    return bytes.fromhex((package.ROOT / "backend" / ("market." + name)).read_text())


def boundary(code, minimum):
    """Fresh pool for every probe. Both external calls must follow the gate."""
    with live_market(code) as (v1, rpc, m):
        token, pool = m.t[0], m.p[0]

        def tx(target, name, args, value=0):
            return {"from": v1.address(m.users[0]), "to": v1.address(target),
                    "data": v1.calldata(m.s, name, args), "value": hex(value), "gas": hex(1_000_000)}

        for setup in (tx(m.f, "setup", [token]), tx(token, "approve", [pool, v1.MAX])):
            assert rpc.send(setup)["status"] == "0x1"
        for value in (minimum - 1, minimum, minimum + 1):
            req = tx(pool, "addLiquidity", [0, 10000, v1.FUTURE], value)
            assert rpc.query(req) == (v1.REVERT if value < minimum else v1.result(value))
            trace = rpc.call("debug_traceCall", req, "latest", {"tracer": "callTracer"})
            assert len(list(v1.children(trace))) == (0 if value < minimum else 2)
        # Commit a reverted request and a successful seed, then check LP state.
        for value in (minimum - 1, minimum):
            receipt = rpc.send(tx(pool, "addLiquidity", [0, 10000, v1.FUTURE], value))
            assert receipt["status"] == hex(int(value == minimum))
            expected = minimum if value == minimum else 0
            assert rpc.query(tx(pool, "totalSupply", [])) == v1.result(expected)
            assert rpc.query(tx(pool, "balanceOf", [m.users[0]])) == v1.result(expected)
        return m.info["deployed"]["poolA"]["gas"]


def specialization():
    # Infer both strict comparisons alongside the fee change.
    # These are hints only. The model checker still compares whole methods.
    files = changed("> 255")
    files["Exchange.hence"] = files["Exchange.hence"].replace(b"997", b"998")
    files["ExchangeActions.hence"] = files["ExchangeActions.hence"].replace(
        b"require tokens >= minTokens", b"require tokens > minTokens")
    wanted, local = market_fee.operands(files, model=True)
    assert wanted == (998, 1000, 1, 255, 1, 0, 0) and local == (997, 1000, 0, 10**9, 0, 0, 0)
    with TemporaryDirectory() as tmp:
        stage = Path(tmp)
        package.write(package.read(SOURCE, package.SOURCES), stage / market_fee.TEMPLATE.parent)
        market_fee.configure(stage, wanted, local)
        assert package.read(stage / market_fee.TEMPLATE.parent, package.SOURCES) == files
    # An earlier external call prevents inferring a seed bound.
    name = "ExchangeActions.hence"
    files[name] = (files[name].replace(b" && msg.value > 255", b"")
                   .replace(b"require registered == self", b"require registered == self && msg.value > 255"))
    with TestCase().assertRaisesRegex(ValueError, "missing seed guard"):
        market_fee.operands(files, model=True)


def exercise(anvil):
    guards = [">= 1000000000", ">= 1000000001", "> 255", ">= 256", ">= 255", ">= 0",
              ">= 4294967295", ">= 4294967296", "> 4294967295"]
    source = (SOURCE / "ExchangeActions.hence").read_text()
    plans = market.trade_plans([source.replace(GUARD, "msg.value " + guard) for guard in guards])
    published = original("runtime.hex")
    at = published.index(b"\x63" + (10**9).to_bytes(4, "big")) + 1
    _, labels, mode = market.link_runtime(plans[0])
    for guard, plan in zip(guards, plans, strict=True):
        op, n = guard.split()
        minimum = max(1, int(n) + (op == ">"))
        assert plan["liquidity"]["minimum"] == minimum
        assert plan["liquidity"]["floor"] == [op == ">", int(n)]
        compact, compact_labels, _ = market.link_runtime(plan)
        width = (minimum.bit_length() + 7) // 8
        assert len(compact) == len(published) + width - 4
        assert (compact_labels == labels) == (width == 4)
        if width > 4:
            with TestCase().assertRaisesRegex(ValueError, "PUSH width"):
                market.link_runtime(plan, fixed_seed=True)
            with TestCase().assertRaisesRegex(ValueError, "effective initial payment exceeds PUSH4"):
                market_fee.operands(changed(guard), model=True)
            continue
        code, bound, variant = market.link_runtime(plan, fixed_seed=True)
        assert (bound, variant) == (labels, mode)
        assert code == published[:at] + minimum.to_bytes(4, "big") + published[at+4:]
        boot = market.lp.creation({"slots": [], "initial": []}, {}, code)
        gas = inventory_profile.creation({"initial": []}, boot, code)
        if anvil:
            assert boundary(code, minimum) == gas
        print(guard, minimum, len(code), gas, flush=True)


def replay(work, folder, source):
    """The one changed input disqualifies the original V1 gas comparison."""
    import service_receipts
    trace = work / "history"
    subprocess.run([sys.executable, "-B", package.ROOT / "bench/v1_market_history.py",
                    "--package", folder, "--minimum-initial", "256", "--output", trace],
                   cwd=work, check=True)

    def requests(path):
        keys = ("from", "to", "input", "value", "timestamp", "gasLimit")
        return {row["index"]: {k: row[k] for k in keys}
                for row in map(json.loads, (path / "history.jsonl").read_text().splitlines())
                if row["type"] != "CREATE"}

    expected = requests(package.ROOT / "bench/results/v1-market/replay")
    assert expected[38]["value"] == 999999999
    expected[38]["value"] = 255
    assert requests(trace) == expected
    files = package.read(folder, package.IMAGES)
    with TestCase().assertRaisesRegex(ValueError, "unaligned transactions at 38"):
        service_receipts.prepare(files, trace, True, "DSL.Exchange.Full.program")
    report = json.loads(hence(work, "verify", source, folder, *FLAGS, "--replay", trace).splitlines()[-1])
    assert report["scope"] == "Market.ModelDelivery" and report["trust"]["policy"] == "native"
    assert report["initialPayment"]["effectiveMinimum"] == 256
    assert any("Tail.Graph.all" in x["claim"] for x in report["trust"]["additional"])
    assert report["replay"]["transactions"] == 173 and report["replay"]["nested"] == 190
    print("Verified 173 receipts, 190 children, changed input 38", flush=True)


def certify(work, *, anvil=False):
    source, folder = work / "source", work / "package"
    package.write(changed("> 255"), source)
    assert "reference ExchangeActions.hence" in hence(
        work, "explain", source, *FLAGS[:-2], reject=True)
    checked = None
    for action in ("build", "verify"):
        report = json.loads(hence(work, action, source, folder, *FLAGS).splitlines()[-1])
        assert report["scope"] == "Market.ModelDelivery" and report["trust"]["policy"] == "native"
        assert report["initialPayment"] == dict(comparison=">", amount=255, effectiveMinimum=256)
        assert any("Tail.Graph.all" in x["claim"] for x in report["trust"]["additional"])
        assert report["swapFee"] == dict(net=997, scale=1000)
        assert checked is None or checked == report
        checked = report
        print(action, report["scope"], report["initialPayment"], flush=True)
    if anvil:
        replay(work, folder, source)
    files = package.read(folder, package.FILES)
    assert package.read(folder, package.SOURCES) == changed("> 255")
    for name in package.IMAGES:
        canonical = b"0x" + original(name).hex().encode() + b"\n"
        assert canonical != files[name]
        files[name] = canonical
    stale = work / "stale"
    package.write(files, stale)
    out = hence(work, "verify", source, stale, *FLAGS, reject=True)
    assert "type mismatch" in out.lower(), out


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--anvil", action="store_true", help="check both sides of each threshold on Cancun")
    parser.add_argument("--model", action="store_true", help="rebuild and verify Market.ModelDelivery")
    opts = parser.parse_args()
    exercise(opts.anvil)
    specialization()
    if opts.model:
        with TemporaryDirectory() as tmp:
            certify(Path(tmp), anvil=opts.anvil)

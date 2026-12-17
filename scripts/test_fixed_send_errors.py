"""Compile a CheckedMax AMM with typed entry guards, then forge both swap paths."""
import argparse
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from allowance_fixture import ROOT, chain
from backend.fixed_sends import Send
import fixed_views as compiler
from fixed_token_fixture import TRUE
from test_fixed_measured_swap import launch
from test_quoted_market_evm import payout


def market(liquidity=False):
    name = "LiquidityMarket" if liquidity else "QuotedMarket"
    src = (ROOT / f"examples/fixed/{name}.lean").read_text()
    if liquidity:
        src = (src.replace("LiquidityMarket", "GuardedLiquidity")
               .replace("  constructor(", "  error AlreadySeeded(uint256)\n  constructor(")
               .replace("require (s.supply = 0 ∧ 0 < ax ∧ 0 < ay)",
                        "require (s.supply = 0) else AlreadySeeded(s.supply)\n    require (0 < ax ∧ 0 < ay)"))
    exchange = "  internal exchange(input, output, n, minimum) => do"
    return (src.replace("QuotedMarket", "GuardedMarket")
            .replace("  constructor(", "  error EmptyInput(uint256)\n  constructor(")
            .replace(exchange, exchange + "\n    require (0 < n) else EmptyInput(n)"))


def exercise(rpc, package):
    f, coins, pool, data, log = launch(rpc, package)
    owner = f.deployer
    reserves = [100_000, 130_000]
    for token, n in zip(coins, reserves, strict=True):
        assert not f.send(owner, token, data("transfer(address,uint256)", pool, n), reply=TRUE,
                          logs=[log(token, "Transfer", owner, pool, n)])
        assert not f.send(owner, token, data("approve(address,uint256)", pool, 100), reply=TRUE,
                          logs=[log(token, "Approval", owner, pool, 100)])
    for i, side in enumerate("XY"):
        sell = f"sell{side}(uint256,uint256)"
        assert not f.send(owner, pool, data(sell, 0, 42), ok=False, reply=data("EmptyInput(uint256)", 0))
        assert not f.send(owner, pool, data(sell, 0), ok=False)  # ABI length check wins
        j = 1-i
        dy = payout(reserves[i], reserves[j], 100, 997)
        assert len(f.send(owner, pool, data(sell, 100, dy+1), ok=False)) == 4
        logs = [log(coins[i], "Transfer", owner, pool, 100), log(coins[j], "Transfer", pool, owner, dy)]
        assert len(f.send(owner, pool, data(sell, 100, dy), logs=logs)) == 5
        reserves[i] += 100
        reserves[j] -= dy


def mutate(src, package):
    source = compiler.prelude(src)
    plans = compiler.propose(source, src.stem)
    x, y = plans[6]
    for index, args in (("1", []), ("0", [["temp", 0]]), ("0", [["arg", 2]])):
        try:
            Send.parse(dict(x, errors={index: dict(selector=0, args=args)}))
        except ValueError:
            pass
        else:
            raise AssertionError("accepted an invalid guard or unbound source")

    # One replay, two independent failures. Re-lift the changed bytes and
    # keep the specification intact. The methods must not share this body.
    x["errors"]["0"]["selector"] ^= 1
    y["errors"]["0"]["args"] = [["arg", 1]]
    wrong = compiler.generate_package("build", src, None, "native", src.read_text(),
                                      proposal=compiler.Proposal(src.stem, source, plans))
    assert wrong["runtime.hex"] != (package / "runtime.hex").read_text()
    assert wrong["abi.json"] == (package / "abi.json").read_text()
    try:
        compiler.replay(wrong, "native")
    except SystemExit as exc:
        errors = re.findall(r"(\w+\.lean):(\d+):\d+: error", str(exc))
        lines = wrong["Certificate.lean"].splitlines()
        expected = {i for i, line in enumerate(lines, 1) if "replay_sequence_errors" in line}
        if len(expected) != 2 or set(errors) != {("Certificate.lean", str(i)) for i in expected}:
            raise
    else:
        raise AssertionError("accepted modified error payloads")


def check(tmp):
    src = tmp / "GuardedMarket.lean"
    src.write_text(market())
    package = tmp / "package"
    compiler.run("build", src, package, "native")
    abi = json.loads((package / "abi.json").read_bytes())
    assert [(e["name"], e["inputs"]) for e in abi if e["type"] == "error"] == [
        ("EmptyInput", [{"name": "", "type": "uint256"}])]
    assert "Timed.TotalWithPeers" in (package / "Expected.lean").read_text()
    with chain.anvil() as rpc:
        exercise(rpc, package)
    mutate(src, package)
    print("Verified guarded swaps and rejected forged pre-call selectors and arguments")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions must be enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--liquidity", action="store_true",
                        help="also replay a slot-valued error and checked rounding in LiquidityMarket")
    args = parser.parse_args()
    with TemporaryDirectory() as folder:
        tmp = Path(folder)
        check(tmp)
        if args.liquidity:
            src = tmp / "GuardedLiquidity.lean"
            src.write_text(market(liquidity=True))
            package = tmp / "liquidity"
            compiler.run("build", src, package, "native")
            abi = json.loads((package / "abi.json").read_bytes())
            assert [e["name"] for e in abi if e["type"] == "error"] == ["AlreadySeeded", "EmptyInput"]
            assert "Timed.TotalWithPeers" in (package / "Expected.lean").read_text()

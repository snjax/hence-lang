"""Independently reproduce one full swap from fixture.json and record its receipt."""
import argparse
import json

from bench import ROOT, ETH, DEADLINE, MAX, Scenario, compile_code, local_node, signatures


def capture(rpc, fixtures, creation):
    point = rpc("evm_snapshot")
    try:
        s = Scenario(rpc, fixtures, signatures(rpc))
        s.a = s.deploy(creation)[0]
        s.b = s.deploy(creation)[0]
        s.prepare_checks()
        for pool, token in ((s.a, s.t1), (s.b, s.t2)):
            s.act("setup", "register", token, pool, target=s.registry, measure=False)
            s.act("approve", "approve", pool, MAX, target=token, measure=False)
        s.act("deposit1", "addLiquidity", 0, 100000*ETH, DEADLINE, value=100*ETH)
        s.act("deposit2", "addLiquidity", 0, 300000*ETH, DEADLINE, value=200*ETH, target=s.b)
        before = s.fixture()
        assert before == json.loads((ROOT/"fixture.json").read_text())
        method, value = "ethToTokenSwapInput", ETH // 10
        out = s.act("exchange", method, 1, DEADLINE, value=value)
        after = s.fixture()
        assert after["balance"] == before["balance"] + value
        assert after["tokenBalance"] == before["tokenBalance"] - int(out, 16)
        assert after["slots"] == before["slots"]
        assert len(s.trace[-1]["logs"]) == 2
        return {
            "address": s.a, "sender": s.alice, "value": value, "balance": after["balance"],
            "timestamp": after["timestamp"], "calldata": s.trace[-1]["tx"]["data"], "returndata": out,
            "method": method, "slots": before["slots"],
            "token": {**before["token"], "afterSlots": after["token"]["slots"]},
            "logs": [{"address": a, "topics": topics, "data": data} for a, topics, data in s.trace[-1]["logs"]],
        }
    finally:
        if not rpc("evm_revert", point):
            raise RuntimeError("Cannot reset the local chain")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Python assertions required")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    fixture_code = compile_code("Fixture.sol", "Solidity", 200)
    with local_node() as client:
        ref = capture(client, fixture_code, (ROOT/"upstream/exchange.txt").read_text().strip())
        candidate = capture(client, fixture_code, (ROOT/"creation.hex").read_text().strip())
    assert ref == candidate
    output = json.dumps(candidate, indent=2)+"\n"
    if args.check:
        assert output == (ROOT/"swap.json").read_text()
    else:
        (ROOT/"swap.json").write_text(output)
    print("verified swap.json")

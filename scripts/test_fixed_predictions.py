"""Forecast independent Fixed calls with a fresh token book for each request."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from fixed_prediction_inputs import render
from test_fixed_constructor_cli import FIXED, ROOT, fem

CLIENT, CREATOR, TRADER, X, Y = 300, 100, 400, 200, 201
BALANCE = "balanceOf(address)"
PULL = "transferFrom(address,address,uint256)"
SEND = "transfer(address,uint256)"


def request(selector, *words):
    return dict(sender=TRADER, data=selector + "".join(f"{word:064x}" for word in words))


def collection(*, allowance=100):
    token = dict(address=X, creator=CREATOR,
                 transfers=[dict(to=CLIENT, amount=7), dict(to=TRADER, amount=100)],
                 approvals=[dict(owner=TRADER, spender=CLIENT, amount=allowance)])
    # Each call starts from the constructor and the same initial book. Replaying
    # as a series would return 107 instead of 7 and exhaust the allowance.
    balance = request("0xb69ef8a8")
    collect = request("0xce3f865f", 100)
    return dict(client=CLIENT, creator=CREATOR, args=[X], certifiedTokens=[token],
                requests=[balance, collect, dict(balance, timestamp=8), collect], timestamp=5)


def share_pool(*, minimum=181):
    batch = collection()
    batch["args"].append(Y)
    batch["certifiedTokens"][0]["transfers"][0]["amount"] = 1000
    batch["certifiedTokens"].append(dict(address=Y, creator=CREATOR, transfers=[dict(to=CLIENT, amount=2000)]))
    # sellX must re-read 1100 after transferFrom. Reusing 1000 makes received = 0.
    batch["requests"] = [request("0x8f27d100", 100), request("0x39d282cb", 100, minimum)]
    return batch


def encoded(batch):
    return json.dumps(batch).encode()


def parser_checks():
    batch = collection()
    rendered = render(encoded(batch))
    assert "def forecast : Calls.Forecast.Batch" in rendered
    assert "args := [200]" in rendered and "timestamp := 5" in rendered
    assert "data := [182, 158, 248, 168], timestamp := 8" in rendered
    assert "timestamp := 0" in rendered and "approvals := [(400, 300, 100)]" in rendered
    no_time = share_pool()
    del no_time["timestamp"]
    assert render(encoded(no_time)).count("timestamp := 0") == 3

    token, = batch["certifiedTokens"]
    call = batch["requests"][0]
    bad = [dict(batch, client=True), dict(batch, creator=-1), dict(batch, timestamp=2**256),
           dict(batch, args="1"), dict(batch, args=[2**256]), dict(batch, requests=[]),
           dict(batch, certifiedTokens=[]), dict(batch, certifiedTokens=[token, token]),
           dict(batch, storage={})]
    bad.extend(dict(batch, requests=[dict(call, **patch)]) for patch in (
        dict(data="0x0"), dict(data="0x00\n#eval 3"), dict(data=[1]), dict(sender=2**160),
        dict(timestamp=True), dict(returns=[7]), dict(gas=1000)))
    bad.extend(dict(batch, certifiedTokens=[dict(token, **patch)]) for patch in (
        dict(materialize=False), dict(address=2**160), dict(creator="100"),
        dict(transfers=[dict(to=CLIENT, amount=-1)]),
        dict(approvals=[dict(owner=TRADER, spender=CLIENT, amount=2**256)])))
    duplicate = encoded(batch).replace(b'"sender":', b'"sender": 0, "sender":', 1)
    for raw in [duplicate, *map(encoded, bad)]:
        try:
            render(raw)
        except ValueError:
            continue
        raise AssertionError(f"accepted malformed input {raw}")


def check_cli(work, name, batch, expected, negatives):
    source = ROOT / "examples/fixed" / (name + ".lean")
    path, package = work / (name + ".json"), work / name
    path.write_bytes(encoded(batch))
    args = (source, package, *FIXED, "--trust", "native", "--gas", "--requests", path)

    def run(action):
        return json.loads(fem(action, *args).splitlines()[-1])["gas"]

    report = run("build")
    assert run("verify") == report
    result = report["token"]["requests"]
    assert result["sha256"] == sha256(path.read_bytes()).hexdigest() and result["scope"]
    methods = {row["signature"]: row for row in report["methods"]}
    for call, (signature, returned, requests) in zip(result["calls"], expected, strict=True):
        assert call["signature"] == signature and call["returns"] == returned
        assert call["requests"] == methods[signature]["requests"] == requests
        assert 0 < call["frame"] == methods[signature]["frame"]
    for invalid in negatives:
        path.write_bytes(encoded(invalid))
        fem("verify", *args, reject="fem:")
    print(f"{name} checked {len(expected)} independent predictions and {len(negatives)} refusals")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--parser-only", action="store_true", help="skip certificate builds")
    if not __debug__:
        parser.error("assertions are required")
    args = parser.parse_args()
    parser_checks()
    if args.parser_only:
        return
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        check_cli(work, "Collection", collection(),
                  [("balance()", [7], [BALANCE]), ("collect(uint256)", [], [PULL])] * 2,
                  [collection(allowance=99), dict(collection(), requests=[request("0xce3f865f")]),
                   dict(collection(), certifiedTokens=collection()["certifiedTokens"] * 2)])
        check_cli(work, "SharePool", share_pool(),
                  [("quoteX(uint256)", [181], [BALANCE, BALANCE]),
                   ("sellX(uint256,uint256)", [], [BALANCE, BALANCE, PULL, BALANCE, SEND])],
                  [share_pool(minimum=182)])


if __name__ == "__main__":
    main()

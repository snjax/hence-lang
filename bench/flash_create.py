"""Replay Flash on three actual CREATE addresses, on a fresh local Cancun chain."""
import argparse
import json
from pathlib import Path

import flash_allowance
from flash_compare import Trace
from flash_grant import deploy
from run import isolated, toolchain
from v1 import SUPPLY, chain, check_gas_schedule

# flash_allowance has put scripts/ on the module path.
import land_flash as profile


class Local(Trace):
    lender, asset = hex(profile.POOL), hex(profile.TOKEN)


def replay(rpc, case, files):
    n, x, y, requests = case
    result = json.loads(files["scenario.json"])
    lender, token, client = result["deployments"]
    c = Local(rpc)
    assert c.owner == result["sender"]
    assert c.lender == lender["address"] and c.asset == token["address"]

    def nonce(address, expected):
        assert int(rpc.call("eth_getTransactionCount", address, "latest"), 16) == expected

    def images(key):
        return [bytes.fromhex(files[f"{key}.{kind}.hex"]) for kind in ("creation", "runtime")]

    nonce(c.owner, 0)
    for d in result["deployments"]:
        nonce(d["address"], 0)
        assert rpc.call("eth_getCode", d["address"], "latest") == "0x"
    pool, created = deploy(c, *images("lender"), lender["gas"], lender["gas"])
    assert pool == c.lender and not created["logs"]
    nonce(c.owner, 1)
    asset, minted = deploy(c, *images("token"), token["gas"], token["gas"])
    assert asset == c.asset
    assert chain.logs(minted) == [c.event(asset, "Transfer", [0, c.owner], SUPPLY)]
    nonce(c.owner, 2)
    borrower = flash_allowance.create(c, *images("borrower"), client["gas"], n, 92, 70_000)
    assert borrower == client["address"]
    nonce(c.owner, 3)
    for d in result["deployments"]:
        nonce(d["address"], 1)
    c.views([(asset, "balanceOf", [c.owner], SUPPLY)])
    c.script = profile.frames(x, y, requests)
    c.provision(pool, x)
    c.provision(borrower, y)
    c.views([(asset, "balanceOf", [c.owner], SUPPLY - x - y)])
    previous = dict(pool=x, borrower=y, allowance=n, fees=0)
    flash_allowance.check_state(c, borrower, previous)
    for i, (amount, expected) in enumerate(zip(requests, result["receipts"], strict=True)):
        flash_allowance.loan(c, borrower, i, amount, previous, expected)
        previous = expected
    assert not c.script
    nonce(c.owner, 5 + len(requests))
    print(json.dumps({"allowance": n, "deployments": result["deployments"],
                      "amounts": requests, "loanGas": list(c.gas.values()),
                      "accepted": [r["success"] for r in result["receipts"]]}), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scenario", type=Path, nargs="?",
                        default=toolchain.ROOT / "examples/flash/allowance.json")
    parser.add_argument("--bundle", type=Path, help="require exact output from scripts/land_flash.py")
    parser.add_argument("--boundaries", action="store_true", help="also run eight boundary scenarios")
    args = parser.parse_args()
    case, source = profile.request(args.scenario)
    package = profile.Profile()
    files = profile.artifacts(package, case, source)
    if args.bundle:
        profile.verify_outputs(args.bundle, files)
    toolchain.activate()
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        with isolated(rpc):
            replay(rpc, case, files)
        if args.boundaries:
            for other in flash_allowance.CASES:
                with isolated(rpc):
                    replay(rpc, other, profile.artifacts(package, other))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python with assertions enabled.")
    main()

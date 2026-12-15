"""Certify a transfer between two reads, then compare the three actual children on Cancun."""
import argparse
from copy import deepcopy
from dataclasses import replace
from unittest.mock import patch
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import fixed_roles as roles
import fixed_token_link as token
import fixed_views as views
from backend.fixed_sends import Send
from test_market import rejected

SOURCE = views.fixed.ROOT / "examples/fixed/Receipts.lean"


def controls(package):
    contract = json.loads((package / "assumptions.json").read_bytes())
    call, = contract["calls"]
    assert call["reads"] == [0, 2]
    assert [step["signature"] for step in (call, *call["following"])] == [
        "balanceOf(address)", "transferFrom(address,address,uint256)", "balanceOf(address)"]
    assert call["writes"] == [[1, "temp0"], [2, "temp1"]]
    row = deepcopy(call)
    for step in (row, *row["following"]):
        del step["signature"]
    assert Send.parse(row).reads == (0, 2)
    for reads in ([0, 0], [0, 1, 2], [-1], [True], [0, 3], [2, 0]):
        rejected(lambda: Send.parse(dict(row, reads=reads)), "invalid read positions")
    bad = deepcopy(row)
    bad["following"][0]["args"][2] = "temp1"
    rejected(lambda: Send.parse(bad), "invalid nested external call")
    bad = deepcopy(row)
    bad["writes"][0][1] = "temp2"
    rejected(lambda: Send.parse(bad), "invalid post-call write")


def inconsistent_output(directory):
    # A valid DSL and plan, a faulty emitter. The checker must catch this
    # before publishing any package, even though every value fits a word.
    parse = Send.parse
    def swap(row):
        return replace(parse(row), writes=((1, "temp1"), (2, "temp0")))
    with patch.object(Send, "parse", swap):
        rejected(lambda: views.run("build", SOURCE, directory, "native"), "overlay")
    assert not directory.exists()
    print("Lean rejected swapped pre-payment and post-payment observations")


def exercise(rpc, package):
    from allowance_fixture import encode
    from fixed_token_fixture import TRUE, TokenFixture, check_call
    from scenario import word

    f = TokenFixture(rpc, package, {
        "prior()": ("view", ["uint256"]), "current()": ("view", ["uint256"]),
        "deposit(uint256)": ("nonpayable", []),
    })
    tags, token = f.tags, f.token
    payer = rpc.call("eth_accounts")[1]
    client = f.install(f.deployer, token)
    read = tags["balanceOf"] + word(client)
    f.fund(payer, 50)
    f.approve(payer, client, 40)
    prior = balance = 0
    remaining = 40
    for n in (7, 16, 18, 0, 17, 1):
        before = balance
        ok = n <= remaining
        data = tags["deposit"] + word(n)
        logs = [f.event("Transfer", payer, client, n)] if ok else []
        calls = f.send(payer, client, data, ok=ok, logs=logs)
        assert len(calls) == (3 if ok else 2)
        assert not check_call(calls[0], "STATICCALL", client, token, read, "0x"+word(before))
        error = tags["ERC20InsufficientAllowance"] + encode((client, remaining, n))
        assert not check_call(calls[1], "CALL", client, token,
                              tags["transferFrom"] + encode((payer, client, n)), TRUE if ok else error, ok)
        if ok:
            prior, balance, remaining = before, before+n, remaining-n
            assert not check_call(calls[2], "STATICCALL", client, token, read, "0x"+word(balance))
        rpc.check([("eth_call", [{"to": target, "data": method}, "latest"], "0x"+word(value))
                   for target, method, value in [(client, tags["prior"], prior),
                                                 (client, tags["current"], balance),
                                                 (token, read, balance),
                                                 (token, tags["allowance"]+encode((payer, client)), remaining)]],
                  "local snapshots and ERC20 state")
    print("Six mixed histories checked on Cancun, including two refusals and a zero transfer")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", type=Path)
    parser.add_argument("--anvil", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    with TemporaryDirectory() as tmp:
        package = args.package or Path(tmp) / "package"
        if not args.package:
            views.run("build", SOURCE, package, "native")
        controls(package)
        rejected(lambda: token.require_acknowledgements(
            {"assumptions.json": (package / "assumptions.json").read_bytes()}), "link-roles")
        inconsistent_output(Path(tmp) / "inconsistent")
        out = Path(tmp) / "Linked.lean"
        roles.link(SOURCE, package, [], ["asset"], out, trust="native")
        statement = out.read_text().split("def Delivery : Prop :=")[-1].split("#eval", 1)[0]
        for goal in ("Timed.TokenThread", "Timed.TokenHistory", "Timed.ThreadedRoles", "Timed.TokenRoutes", "TokenPeer.Effects"):
            assert goal in statement, goal
        if args.anvil:
            from allowance_fixture import chain
            with chain.anvil() as rpc:
                exercise(rpc, package)


if __name__ == "__main__":
    main()

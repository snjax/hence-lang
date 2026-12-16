"""Build the fixed-supply token with the general Fixed engine and run it on Cancun.

    python3 -B scripts/test_fixed_token.py
    python3 -B scripts/test_fixed_token.py --package .work/Token/package
    python3 -B scripts/test_fixed_token.py --package .work/Token/package --skip-zero
"""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from allowance_fixture import ROOT, chain, create, execute, hexfile, signature, word
from scenario import Case, MAX, Model, validation

SOURCE = ROOT / "examples/fixed/Token.lean"


class Token(Model):
    # The example has no typed errors. Exercise the common ERC-20 behavior
    # on nonzero actors, independently of the physical storage layout.
    def error(self, name, *args):
        assert name in ("InsufficientBalance", "InsufficientAllowance")
        return False, "0x", []


def check_abi(abi):
    constructor, = (e for e in abi if e["type"] == "constructor")
    assert constructor["stateMutability"] == "nonpayable"
    assert [p["type"] for p in constructor["inputs"]] == ["uint256"]
    assert len(abi) == 9
    assert {signature(e): (e["stateMutability"], [o["type"] for o in e["outputs"]])
            for e in abi if e["type"] == "function"} == {
        "totalSupply()": ("view", ["uint256"]),
        "balanceOf(address)": ("view", ["uint256"]),
        "allowance(address,address)": ("view", ["uint256"]),
        "transfer(address,uint256)": ("nonpayable", ["bool"]),
        "approve(address,uint256)": ("nonpayable", ["bool"]),
        "transferFrom(address,address,uint256)": ("nonpayable", ["bool"]),
    }
    for name in ("Transfer", "Approval"):
        event, = (e for e in abi if e["type"] == "event" and e["name"] == name)
        assert signature(event) == name + "(address,address,uint256)" and not event["anonymous"]
        assert [p["indexed"] for p in event["inputs"]] == [True, True, False]


def zero_trace(rpc, tx):
    # The default Anvil node does not record transaction steps. Replay against
    # the state immediately before sending this same transaction.
    trace = rpc.call("debug_traceCall", tx, "latest",
                     {"disableMemory": True, "disableStack": True, "disableStorage": True})
    ops = [step["op"] for step in trace["structLogs"]]
    # A missing trace must not look like a successful fast path.
    assert not trace["failed"] and trace["returnValue"] == "0x" + word(1)
    assert "LOG3" in ops and ops[-1] == "RETURN", ops
    return [op for op in ops if op in ("SLOAD", "SSTORE")]


def exercise(rpc, package, *, skip_zero=False):
    from fixed_views import _suffix_hint
    assert rpc.call("anvil_nodeInfo")["hardFork"] == "Cancun"
    abi = json.loads((package / "abi.json").read_bytes())
    check_abi(abi)
    selectors = {e["name"]: rpc.keccak(signature(e).encode())[2:10] for e in abi if e["type"] == "function"}
    topics = {e["name"]: rpc.keccak(signature(e).encode()) for e in abi if e["type"] == "event"}
    init, code = (hexfile(package / f"{name}.hex") for name in ("creation", "runtime"))
    allow_suffix = _suffix_hint(init)
    alice, bob, carol = rpc.call("eth_accounts")[:3]

    def deploy(actors, supply, suffix=""):
        owner, spender, recipient = actors
        token = create(rpc, owner, code, init + bytes.fromhex(word(supply) + suffix), gas=1_000_000)
        model = Token({"supply": supply}, actors, token, topics)

        def check(label):
            model.snapshot()  # Conserved sum and word bounds.
            reads = [("totalSupply", (), supply)]
            reads.extend(("balanceOf", (account,), n) for account, n in model.balances.items())
            reads.extend(("allowance", pair, n) for pair, n in model.allowances.items())
            rpc.check([("eth_call", [{"from": recipient, "to": token,
                                     "data": Case("", recipient, method, args).encode(selectors)},
                                    "latest"], "0x" + word(n)) for method, args, n in reads], label)

        check("constructor")
        cases = [
            Case("zero", recipient, "transfer", (owner, 0)),
            Case("zero self", owner, "transfer", (owner, 0)),
            Case("self", owner, "transfer", (owner, supply)),
            Case("zero delegated", spender, "transferFrom", (owner, recipient, 0)),
            Case("finite", owner, "approve", (spender, 7)),
            Case("zero with finite allowance", spender, "transferFrom", (owner, recipient, 0)),
            Case("reset", owner, "approve", (spender, 5)),
            Case("over limit", spender, "transferFrom", (owner, recipient, 6)),
            Case("self spends allowance", spender, "transferFrom", (owner, owner, 2)),
            Case("remainder", spender, "transferFrom", (owner, recipient, 3)),
            Case("insufficient balance", recipient, "transfer", (owner, 4)),
            Case("failed self", recipient, "transfer", (recipient, 4)),
            Case("over balance", recipient, "approve", (spender, 4)),
            Case("failed debit", spender, "transferFrom", (recipient, owner, 4)),
            Case("renew", owner, "approve", (spender, 8)),
            Case("revoke", owner, "approve", (spender, 0)),
            Case("revoked", spender, "transferFrom", (owner, recipient, 1)),
            Case("unlimited", owner, "approve", (spender, MAX)),
            Case("zero self unlimited", spender, "transferFrom", (owner, owner, 0)),
            Case("move all", spender, "transferFrom", (owner, recipient, max(0, supply - 3))),
            Case("empty", spender, "transferFrom", (owner, recipient, 1)),
            Case("restore", recipient, "transfer", (owner, supply)),
        ]
        cases.extend(validation(actors, supply, abi, selectors))
        zero_moves = {}
        for case in cases:
            ok, reply, logs = model.step(case)
            tx = {"from": case.sender, "to": token, "data": case.encode(selectors),
                  "value": hex(case.value), "gas": hex(500_000)}
            if skip_zero and ok and case.method in ("transfer", "transferFrom") and case.args[-1] == 0:
                zero_moves[case.label] = zero_trace(rpc, tx)
            else:
                assert rpc.query(tx) == (ok, reply), case
            receipt = rpc.send(tx)
            assert (receipt["status"], chain.logs(receipt)) == (hex(int(ok)), logs), case
            check(case.label)
        if skip_zero:
            assert {"zero", "zero delegated"} <= zero_moves.keys()
            touched = {name: ops for name, ops in zero_moves.items() if ops}
            assert not touched, f"zero transfers accessed persistent storage: {touched}"
        print(f"Checked {len(cases)} calls from initial supply {supply} at {token}")

    # Determine the expected length check from creation.hex, then execute both
    # short and extended inputs. A nonzero suffix must not change the supply.
    tails = ("01", word(17))
    rejects = [(word(1)[:-2], 0), (word(1), 1), (word(1) + tails[0], 1)]
    if not allow_suffix:
        rejects.extend((word(1) + tail, 0) for tail in tails)
    for suffix, value in rejects:
        execute(rpc, {"from": alice, "data": "0x" + init.hex() + suffix, "gas": hex(500_000),
                      "value": hex(value)}, (False, "0x"))
    deploy([alice, bob, carol], 10**24)
    deploy([bob, alice, carol], MAX, tails[0] if allow_suffix else "")
    deploy([carol, bob, alice], 0, tails[1] if allow_suffix else "")
    print("Constructor accepts a suffix" if allow_suffix else "Constructor requires exact length")
    if skip_zero:
        print("Zero transfer and transferFrom emitted Transfer without SLOAD or SSTORE")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--package", type=Path, help="run only the Cancun checks on an existing package")
    parser.add_argument("--skip-zero", action="store_true",
                        help="require zero transfers to emit Transfer without SLOAD or SSTORE")
    if not __debug__:
        parser.error("assertions must be enabled")
    args = parser.parse_args()
    if args.skip_zero and args.package is None:
        parser.error("--skip-zero requires --package")
    with TemporaryDirectory() as tmp:
        package = args.package or Path(tmp) / "package"
        if args.package is None:
            import fixed_views
            fixed_views.run("build", SOURCE, package, "native")
        with chain.anvil() as rpc:
            exercise(rpc, package, skip_zero=args.skip_zero)

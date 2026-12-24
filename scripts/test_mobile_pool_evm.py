"""Transfer LP shares and withdraw both ERC-20 reserves as the new owner on Cancun.

    mkdir -p .work
    python3 -B scripts/test_mobile_pool_evm.py --source > .work/MobilePool.lean
    python3 -B scripts/hence_alpha.py certify .work/MobilePool.lean .work/MobilePool \\
        --engine fixed --trust native --expected-calls 100 --rules examples/fixed/PoolShares.rules
    python3 -B scripts/test_mobile_pool_evm.py .work/MobilePool/package
"""
import argparse
import json
from pathlib import Path

from allowance_fixture import ROOT, chain, signature, word
from backend.generate import SUPPLY
from fixed_token_fixture import TRUE, check_call
from run import MAX
from test_fixed_measured_swap import launch
from test_pool_shares_evm import BALANCE, PUBLIC, PULL, SEND as TRANSFER

MOVE = "send(address,uint256)"


def source(*, ack=False):
    text = (ROOT / "examples/fixed/PoolShares.lean").read_text()
    for anchor, replacement in (
        ("contract PoolShares (", "contract MobilePool ("),
        ("  invariant sumsTo s.shares s.supply", """  invariant sumsTo s.shares s.supply
  event Transfer(indexed address, indexed address, uint256)"""),
        ("  external seed(", """  external send(dst : address, n : uint256) =>
    update s { shares[msg.sender] -= n, shares[dst] += n }
      emit Transfer(msg.sender, dst, n)

  external seed("""),
    ):
        if text.count(anchor) != 1:
            raise ValueError(f"expected one occurrence of {anchor!r} in PoolShares")
        text = text.replace(anchor, replacement)
    if ack:
        text = text.replace("external send(dst : address, n : uint256) =>",
                            "external transfer(dst : address, n : uint256) : bool =>")
    return text


def exercise(rpc, package, *, ack=False):
    selector = TRANSFER if ack else MOVE
    assert source(ack=ack) in (package / "Expected.lean").read_text()
    abi = json.loads((package / "abi.json").read_bytes())
    move, = (e for e in abi if e["type"] == "function" and signature(e) == selector)
    assert move["stateMutability"] == "nonpayable"
    assert [p["type"] for p in move["outputs"]] == (["bool"] if ack else [])
    event, = (e for e in abi if e["type"] == "event" and e["name"] == "Transfer")
    assert signature(event) == "Transfer(address,address,uint256)" and not event.get("anonymous")
    assert [p["indexed"] for p in event["inputs"]] == [True, True, False]

    f, assets, pool, data, log = launch(rpc, package, deploy_gas=1_000_000)
    owner, alice, stranger = rpc.call("eth_accounts")[:3]
    # The first reserve mints the largest initial position backed by this token.
    # Leave distinct, nonzero allowances so a spurious token debit is visible.
    amounts = (SUPPLY, SUPPLY - 17)
    deposits = list(zip(assets, amounts, (7, 13), strict=True))
    for asset, n, left in deposits:
        assert not f.send(owner, asset, data("approve(address,uint256)", pool, n+left), reply=TRUE,
                          logs=[log(asset, "Approval", owner, pool, n+left)])
    pulls = f.send(owner, pool, data(PUBLIC["seed"], *amounts),
                   logs=[log(asset, "Transfer", owner, pool, n) for asset, n, _ in deposits])
    for frame, (asset, n, _) in zip(pulls, deposits, strict=True):
        assert not check_call(frame, "CALL", pool, asset, data(PULL, owner, pool, n), TRUE)

    shares = {owner: amounts[0], alice: 0, stranger: 0, pool: 0}

    def state(label, *, withdrawn=False):
        supply = 0 if withdrawn else amounts[0]
        assert sum(shares.values()) == supply
        reads = [(pool, data(PUBLIC["totalShares"]), supply)]
        reads.extend((pool, data(BALANCE, u), n) for u, n in shares.items())
        for asset, n, left in deposits:
            balances = {owner: SUPPLY-n, pool: 0 if withdrawn else n, alice: n if withdrawn else 0, stranger: 0}
            reads.extend((asset, data(BALANCE, u), v) for u, v in balances.items())
            reads.extend((asset, data("allowance(address,address)", u, pool), left if u == owner else 0)
                         for u in (owner, alice, stranger))
        rpc.check([("eth_call", [{"to": dst, "data": payload}, "latest"], "0x"+word(expected))
                   for dst, payload, expected in reads], label)

    def send(src, dst, n):
        ok = n <= shares[src]
        logs = [log(pool, "Transfer", src, dst, n)] if ok else []
        # Even an unsuccessful send must not enter either token.
        assert not f.send(src, pool, data(selector, dst, n), ok=ok, logs=logs,
                          reply=TRUE if ack and ok else "0x")
        if ok:
            shares[src] -= n
            shares[dst] += n
        state(("send", src, dst, n))

    def denied(src, n):
        assert not f.send(src, pool, data(PUBLIC["removeLiquidity"], n, 0, 0), ok=False)
        state(("denied", src, n))

    state("seed")
    for payload in (data(selector, alice), data(selector, int(alice, 16) + 2**160, 1)):
        assert not f.send(owner, pool, payload, ok=False)
        state("malformed send")
    send(alice, owner, 0)
    send(owner, owner, amounts[0])
    send(owner, alice, MAX)
    send(owner, owner, amounts[0]+1)
    send(owner, alice, 37)
    send(alice, alice, 38)
    send(alice, stranger, 38)
    denied(alice, 38)
    denied(owner, amounts[0])
    send(alice, owner, 37)
    send(owner, alice, amounts[0])
    denied(owner, 1)
    send(owner, alice, 1)

    calls = f.send(alice, pool, data(PUBLIC["removeLiquidity"], amounts[0], *amounts),
                   logs=[log(asset, "Transfer", pool, alice, n) for asset, n, _ in deposits])
    assert len(calls) == 4
    for read, pay, (asset, n, _) in zip(calls[:2], calls[2:], deposits, strict=True):
        assert not check_call(read, "STATICCALL", pool, asset, data(BALANCE, pool), "0x"+word(n))
        assert not check_call(pay, "CALL", pool, asset, data(TRANSFER, alice, n), TRUE)
    shares[alice] = 0
    state("full exit by recipient", withdrawn=True)
    print("MobilePool Cancun OK, LP transfers, debit guards, token isolation and full exit by recipient")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--source", action="store_true", help="print MobilePool.lean derived from PoolShares.lean")
    group.add_argument("package", nargs="?", type=Path, help="test a certified MobilePool package")
    parser.add_argument("--ack", action="store_true", help="use transfer(address,uint256) returning true")
    args = parser.parse_args()
    if args.source:
        print(source(ack=args.ack), end="")
    elif not __debug__:
        parser.error("assertions are required")
    else:
        with chain.anvil() as rpc:
            exercise(rpc, args.package, ack=args.ack)

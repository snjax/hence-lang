"""Exercise SharePool with two independent deployments of the Fixed Token on Cancun.

    python3 -B scripts/test_share_pool_dsl_token.py .work/SharePool/package .work/Token/package

Use --write-scope examples/fixed to refresh the two PairScope request files
or --check-scope examples/fixed to compare them with the observed calls.
"""
import argparse
import json
from pathlib import Path

from allowance_fixture import chain, hexfile
import fixed_pair_scope
from test_fixed_token import check_abi
import test_pool_shares_evm as liquidity
import test_share_pool_evm as shares


class ScopeTrace:
    """Observe Cancun call frames and batched allowance reads in both histories."""

    def __init__(self, rpc, pool, token):
        self.rpc = rpc
        self.images = {"0x"+hexfile(path / "runtime.hex").hex(): name
                       for name, path in (("SharePool", pool), ("Token", token))}
        self.addresses = {}
        self.rows = {name: {} for name in self.images.values()}
        self.tags = {rpc.keccak(sig.encode())[:10]: sig
                     for sig in (shares.ALLOWANCE, shares.APPROVE, shares.PULL)}

    def __getattr__(self, name):
        return getattr(self.rpc, name)

    def call(self, method, *args):
        result = self.rpc.call(method, *args)
        if method == "eth_getCode" and result in self.images:
            self.addresses[args[0]] = self.images[result]
        if method == "debug_traceTransaction":
            self.trace(result)
        return result

    def trace(self, frame):
        # Include reverted children too. The immediate caller spends the
        # allowance, even when the outer transaction originated elsewhere.
        if frame["type"] in ("CALL", "STATICCALL"):
            self.record(frame, frame["input"])
        for child in frame.get("calls", []):
            self.trace(child)

    def check(self, queries, label):
        self.rpc.check(queries, label)
        for method, params, _ in queries:
            if method == "eth_call":
                self.record(params[0], params[0]["data"])

    def record(self, frame, data):
        sig = self.tags.get(data[:10])
        if sig is None or int(frame.get("value", "0x0"), 16):
            return
        # Malformed ABI probes have no PairScope key. In particular, check
        # the destination of transferFrom even though it is not in the key.
        if len(data) < 10 + 64 * (3 if sig == shares.PULL else 2):
            return
        x, y = int(data[10:74], 16), int(data[74:138], 16)
        if x >= 2**160 or (sig != shares.APPROVE and y >= 2**160):
            return
        # Only batched view queries omit the sender. allowance takes both
        # key components from calldata, so its sender is immaterial.
        sender = frame.get("from", "0x" + "00"*20) if sig == shares.ALLOWANCE else frame["from"]
        actor = int(sender, 16)
        key = {shares.APPROVE: (actor, x), shares.PULL: (x, actor), shares.ALLOWANCE: (x, y)}[sig]
        name = self.addresses[frame["to"]]
        if name == "Token" and sig == shares.PULL:
            assert self.addresses[sender] == "SharePool"
        self.rows[name].setdefault(key, {}).setdefault(sig, {"from": sender, "data": data})

    def fixtures(self, folder, write):
        if write:
            folder.mkdir(parents=True, exist_ok=True)
        for name, pairs in self.rows.items():
            # Keep one actual call for each observed writer on a key, or a
            # single allowance request when the key was only read.
            requests = []
            for _, observed in sorted(pairs.items()):
                writers = [observed[sig] for sig in (shares.APPROVE, shares.PULL) if sig in observed]
                requests.extend(writers or [observed[shares.ALLOWANCE]])
            assert {self.tags[q["data"][:10]] for q in requests} == set(self.tags.values())
            path = folder / f"{name}.scope.json"
            if write:
                path.write_text(json.dumps(requests, indent=2) + "\n")
            expected = [(int(q["from"], 16), 0, bytes.fromhex(q["data"][2:])) for q in requests]
            assert fixed_pair_scope.read(path) == expected, f"{path} differs from Anvil calls"
            print(f"{path} covers {len(pairs)} allowance keys in {len(requests)} requests")


def exercise(rpc, pool, token):
    check_abi(json.loads((token / "abi.json").read_bytes()))
    shares.check_abi(pool)
    # Each history starts with new contracts. The liquidity history checks
    # reserves, wallets and allowances after a failed second pull and swaps
    # rejected after a successful debit. The other redeems delegated shares.
    liquidity.exercise(rpc, pool, history_only=True, token_package=token)
    shares.exercise(rpc, pool, token_package=token)
    print("SharePool + two DSL Tokens on Cancun OK, deposits, withdrawals, both swaps and rollback")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pool", type=Path)
    parser.add_argument("token", type=Path)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--write-scope", type=Path, metavar="DIR", help="write observed PairScope requests")
    group.add_argument("--check-scope", type=Path, metavar="DIR", help="check observed PairScope requests")
    if not __debug__:
        parser.error("assertions must be enabled")
    args = parser.parse_args()
    with chain.anvil() as rpc:
        folder = args.write_scope or args.check_scope
        if folder:
            rpc = ScopeTrace(rpc, args.pool, args.token)
        exercise(rpc, args.pool, args.token)
        if folder:
            rpc.fixtures(folder, args.write_scope is not None)

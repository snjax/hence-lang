"""Collect allowance keys from calls to a market and its deployed DSL Tokens."""
import argparse
import json
from pathlib import Path

from allowance_fixture import chain, hexfile
import fixed_pair_scope

APPROVE = "approve(address,uint256)"
ALLOWANCE = "allowance(address,address)"
PULL = "transferFrom(address,address,uint256)"


class ScopeTrace:
    """Observe Cancun call frames and batched allowance reads in both histories."""

    def __init__(self, rpc, pool, token, client, provider, local_pairs, *, direct_pulls=False):
        self.rpc = rpc
        self.client, self.provider = client, provider
        self.direct_spenders = set(rpc.call("eth_accounts")) if direct_pulls else set()
        self.images = {"0x"+hexfile(path / "runtime.hex").hex(): name
                       for name, path in ((client, pool), (provider, token))}
        self.addresses = {}
        self.rows = {provider: {}}
        if local_pairs:
            self.rows[client] = {}
        self.tags = {rpc.keccak(sig.encode())[:10]: sig
                     for sig in (ALLOWANCE, APPROVE, PULL)}

    def __getattr__(self, name):
        return getattr(self.rpc, name)

    def call(self, method, *args):
        result = self.rpc.call(method, *args)
        if method == "eth_getCode" and result in self.images:
            self.addresses[args[0]] = self.images[result]
        if method == "debug_traceTransaction":
            self.trace(result, direct=True)
        return result

    def trace(self, frame, *, direct=False):
        # Include reverted children too. The immediate caller spends the
        # allowance, even when the outer transaction originated elsewhere.
        if frame["type"] in ("CALL", "STATICCALL"):
            self.record(frame, frame["input"], direct=direct)
        for child in frame.get("calls", []):
            self.trace(child)

    def check(self, queries, label):
        self.rpc.check(queries, label)
        for method, params, _ in queries:
            if method == "eth_call":
                self.record(params[0], params[0]["data"])

    def record(self, frame, data, *, direct=False):
        sig = self.tags.get(data[:10])
        if sig is None or int(frame.get("value", "0x0"), 16):
            return
        # Malformed ABI probes have no PairScope key. In particular, check
        # the destination of transferFrom even though it is not in the key.
        if len(data) < 10 + 64 * (3 if sig == PULL else 2):
            return
        x, y = int(data[10:74], 16), int(data[74:138], 16)
        if x >= 2**160 or (sig != APPROVE and y >= 2**160):
            return
        # Only batched view queries omit the sender. allowance takes both
        # key components from calldata, so its sender is immaterial.
        sender = frame.get("from", "0x" + "00"*20) if sig == ALLOWANCE else frame["from"]
        actor = int(sender, 16)
        key = {APPROVE: (actor, x), PULL: (x, actor), ALLOWANCE: (x, y)}[sig]
        name = self.addresses[frame["to"]]
        if name == self.provider and sig == PULL:
            if direct:
                assert sender in self.direct_spenders
            else:
                assert self.addresses[sender] == self.client
        self.rows[name].setdefault(key, {}).setdefault(sig, {"from": sender, "data": data})

    def fixtures(self, folder, write):
        if write:
            folder.mkdir(parents=True, exist_ok=True)
        for name, pairs in self.rows.items():
            # Keep one actual call for each observed writer on a key, or a
            # single allowance request when the key was only read.
            requests = []
            for _, observed in sorted(pairs.items()):
                writers = [observed[sig] for sig in (APPROVE, PULL) if sig in observed]
                requests.extend(writers or [observed[ALLOWANCE]])
            assert {self.tags[q["data"][:10]] for q in requests} == set(self.tags.values())
            path = folder / f"{name}.scope.json"
            if write:
                path.write_text(json.dumps(requests, indent=2) + "\n")
            expected = [(int(q["from"], 16), 0, bytes.fromhex(q["data"][2:])) for q in requests]
            assert fixed_pair_scope.read(path) == expected, f"{path} differs from Anvil calls"
            print(f"{path} covers {len(pairs)} allowance keys in {len(requests)} requests")


def run(exercise, description, *, client, provider, local_pairs, optional=False, direct_pulls=False):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("pool", type=Path)
    parser.add_argument("token", type=Path, nargs="?" if optional else None)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--write-scope", type=Path, metavar="DIR", help="write observed PairScope requests")
    group.add_argument("--check-scope", type=Path, metavar="DIR", help="check observed PairScope requests")
    if not __debug__:
        parser.error("assertions must be enabled")
    args = parser.parse_args()
    folder = args.write_scope or args.check_scope
    if folder and args.token is None:
        parser.error("scope checks require a Token package")
    with chain.anvil() as rpc:
        if folder:
            rpc = ScopeTrace(rpc, args.pool, args.token, client, provider, local_pairs, direct_pulls=direct_pulls)
        exercise(rpc, args.pool, args.token)
        if folder:
            rpc.fixtures(folder, args.write_scope is not None)

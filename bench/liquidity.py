"""Cancun comparisons for the same two-token pool with multiple LPs."""
import argparse
from contextlib import contextmanager
import json
from pathlib import Path

from compare import compare
from run import MAX, chain, check_gas_schedule, hexfile, isolated, toolchain
from v1 import A, B, POOL, BACKEND, SUPPLY, Profile, amount, digest, words

META = json.loads((BACKEND / "liquidity.json").read_text())
LIMIT = 10**36


class Liquidity(Profile):
    def __init__(self, rpc):
        super().__init__(rpc)
        for sig in ["provide(uint256,uint256,uint256)", "remove(uint256,uint256,uint256)",
                    "transfer(address,uint256)"]:
            key = sig.split("(")[0]
            self.ids[key] = rpc.keccak(sig.encode())[:10]
            self.selectors[sig] = self.ids[key][2:]
        for key in ["Provided", "Removed"]:
            self.events[key] = rpc.keccak(f"{key}(address,uint256,uint256,uint256)".encode())
        assert self.selectors == {item["signature"]: f"{item['selector']:08x}"
                                  for item in META["methods"].values()}

    @contextmanager
    def second(self):
        self.owner, self.other = self.other, self.owner
        try:
            yield
        finally:
            self.owner, self.other = self.other, self.owner

    def check(self, x, y, supply, units, a, b, extra=0):
        # units, a and b refer to the second holder. extra is a direct donation of token A.
        rows = [(POOL, "reservesA", (), x), (POOL, "reservesB", (), y), (POOL, "totalShares", (), supply),
                (POOL, "balanceOf", (self.owner,), supply-units), (POOL, "balanceOf", (self.other,), units)]
        for asset, held, balance in [(A, x+extra, a), (B, y, b)]:
            rows += [(asset, "balanceOf", (POOL,), held), (asset, "balanceOf", (self.other,), balance),
                     (asset, "balanceOf", (self.owner,), SUPPLY-held-balance)]
        self.views(rows)

    def change(self, n, a, b, incoming=True):
        name, event = ("provide", "Provided") if incoming else ("remove", "Removed")
        rc, calls = self.call(POOL, name, n, a, b)
        self.nested(calls, [(A, incoming, a, True), (B, incoming, b, True)])
        parties = [self.owner, POOL] if incoming else [POOL, self.owner]
        expected = [self.event(A, "Transfer", parties, a), self.event(B, "Transfer", parties, b),
                    self.event(POOL, event, [self.owner], n, a, b)]
        assert chain.logs(rc) == expected, (chain.logs(rc), expected)
        return amount(rc)

    def send(self, to, n, asset=POOL):
        rc, calls = self.call(asset, "transfer", to, n, reply=words(1))
        assert not calls and chain.logs(rc) == [self.event(asset, "Transfer", [self.owner, to], n)]
        return amount(rc)

    def reject(self, name, *args, steps=()):
        rc, calls = self.call(POOL, name, *args, success=False)
        self.nested(calls, steps)
        assert not rc["logs"]
        return amount(rc)

    def callbacks(self):
        # On each nested call, try a view or a state change. Both must be rejected
        # before the callback can observe the partial deposit / withdrawal.
        for selector in [self.data("totalShares"), self.data("transfer", self.other, 0)]:
            raw = bytes.fromhex(selector[2:])
            # CODECOPY complete calldata from a trailer, call pool, return true to pool.
            body = bytes.fromhex("60" + f"{len(raw):02x}" + "60ff5f395f5f60" + f"{len(raw):02x}" +
                                 "5f" + ("335afa" if len(raw) == 4 else "5f335af1") +
                                 "5060015f5260205ff3")
            observer = body[:3] + bytes([len(body)]) + body[4:] + raw
            with isolated(self.rpc):
                for t in (A, B):
                    self.install(t, observer)
                for name, n, after in [("provide", 7, 107), ("remove", 7, 100)]:
                    _, calls = self.call(POOL, name, n, 7, 14)
                    assert [c["to"] for c in calls] == [A, B]
                    for outer in calls:
                        inner, = outer["calls"]
                        assert inner["to"] == POOL and inner["input"] == selector, inner
                        assert inner["error"] == "execution reverted" and inner.get("output", "0x") == "0x"
                        assert not inner.get("calls"), inner
                    self.views([(POOL, "totalShares", (), after)])

    def suite(self, init, code):
        with isolated(self.rpc):
            row = super().suite(init, code)
        self.install(POOL, code)
        self.tokens(POOL, [A, B])
        w, f = row["writes"], row["failures"]
        for sender in (chain.ZERO, POOL):
            tx = dict(self.tx(POOL, self.data("seed", 1, 1)), **{"from": sender})
            assert self.rpc.query(tx) == (False, "0x")
        f["provide.empty"] = self.reject("provide", 1, 1, 1)
        f["remove.empty"] = self.reject("remove", 1, 0, 0)
        with isolated(self.rpc):
            self.action("seed", 100, 200, 100, 200)
            self.callbacks()
        with isolated(self.rpc):
            self.action("seed", 100, 2, 100, 2)
            w["remove.oneSided"] = self.change(1, 1, 0, False)
            self.check(99, 2, 99, 0, 0, 0)
        with isolated(self.rpc):
            # After a swap, burning a single share can round both payouts to zero.
            self.action("seed", 100, 2, 100, 2)
            self.action("swapB", 1, 33, 1, 33, False)
            f["remove.dust"] = self.reject("remove", 1, 0, 0)
            self.check(67, 3, 100, 0, 0, 0)
        with isolated(self.rpc):
            self.action("seed", SUPPLY, SUPPLY, SUPPLY, SUPPLY)
            self.reject("provide", LIMIT-SUPPLY, MAX, MAX, steps=[(A, True, LIMIT-SUPPLY, False)])
            self.reject("provide", LIMIT-SUPPLY+1, MAX, MAX)
            self.change(SUPPLY, SUPPLY, SUPPLY, False)
            self.check(0, 0, 0, 0, 0, 0)
        self.action("seed", 13, 23, 13, 23)
        self.check_abi("provide", 1, 1, 2)
        self.check_abi("remove", 1, 1, 1)
        self.check_abi("transfer", self.other, 1)
        for method, args in [("seed", (1, 1)), ("provide", (1, 1, 2)), ("remove", (1, 0, 0)),
                             ("transfer", (self.other, 0))]:
            for sender in ((chain.ZERO,) if method == "transfer" else (chain.ZERO, POOL)):
                tx = dict(self.tx(POOL, self.data(method, *args)), **{"from": sender})
                assert self.rpc.query(tx) == (False, "0x")
        self.check(13, 23, 13, 0, 0, 0)
        for key, name, args in [
            ("provide.zero", "provide", (0, MAX, MAX)), ("provide.huge", "provide", (MAX, MAX, MAX)),
            ("provide.maxA", "provide", (2, 1, 4)), ("provide.maxB", "provide", (2, 2, 3)),
            ("remove.zero", "remove", (0, 0, 0)), ("remove.excess", "remove", (14, 0, 0)),
            ("remove.minA", "remove", (2, 3, 0)), ("remove.minB", "remove", (2, 2, 4)),
            ("transfer.zeroAddress", "transfer", (0, 0)), ("transfer.pool", "transfer", (POOL, 1)),
            ("transfer.dirty", "transfer", (2**160+1, 1)), ("transfer.selfExcess", "transfer", (self.owner, 14)),
        ]:
            f[key] = self.reject(name, *args)
        self.check(13, 23, 13, 0, 0, 0)
        # A direct donation does not change either quote and is not paid to the last LP.
        self.send(POOL, 17, A)
        for t in (A, B):
            self.send(self.other, 1000, t)
        with self.second():
            self.approve(A, POOL, 2)
            f["provide.second"] = self.reject("provide", 2, 2, 4, steps=[(A, True, 2, True), (B, True, 4, False)])
            self.views([(A, "allowance", (self.owner, POOL), 2)])
        self.check(13, 23, 13, 0, 1000, 1000, 17)
        with self.second():
            self.approve(A, POOL, MAX)
            self.approve(B, POOL, MAX)
            w["provide.new"] = self.change(2, 2, 4)
            w["provide.existing"] = self.change(3, 3, 6)
        self.check(18, 33, 18, 5, 995, 990, 17)
        w["transfer.zero"] = self.send(self.other, 0)
        w["transfer.self"] = self.send(self.owner, 13)
        self.check(18, 33, 18, 5, 995, 990, 17)
        w["transfer"] = self.send(self.other, 4)
        self.check(18, 33, 18, 9, 995, 990, 17)
        with self.second():
            w["remove.partial"] = self.change(1, 1, 1, False)
            w["remove.exit"] = self.change(8, 8, 15, False)
        self.check(9, 17, 9, 0, 1004, 1006, 17)
        w["remove.last"] = self.change(9, 9, 17, False)
        self.check(0, 0, 0, 0, 1004, 1006, 17)
        w["reseed"] = self.action("seed", 41, 73, 41, 73)
        self.check(41, 73, 41, 0, 1004, 1006, 17)
        return row


def run(candidate_only=False):
    versions = toolchain.activate()
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        harness = Liquidity(rpc)
        creation, runtime = [hexfile(BACKEND / f"liquidity.{kind}.hex") for kind in ("creation", "runtime")]
        assert digest(creation) == META["creation_sha256"] and digest(runtime) == META["runtime_sha256"]
        variants = {(creation, runtime): ["candidate"]}
        if not candidate_only:
            for compiler, (init, deployed, selectors) in toolchain.builds("Liquidity"):
                assert harness.selectors == selectors
                variants.setdefault((bytes.fromhex(init), bytes.fromhex(deployed)), []).append(compiler)
        results = []
        print(f"{'first equivalent config':26} {'init':>5} {'code':>5} {'deploy':>7} "
              f"{'writes':>9} {'reads':>7} {'failures':>8}")
        for (init, code), labels in variants.items():
            with isolated(rpc):
                try:
                    row = harness.suite(init, code)
                except Exception as error:
                    raise RuntimeError(f"measurement failed for {labels}") from error
            totals = {k: sum(row[k].values()) for k in ("writes", "reads", "failures")}
            print(f"{labels[0]:26} {len(init):5} {len(code):5} {row['deploy']:7} "
                  f"{totals['writes']:9} {totals['reads']:7} {totals['failures']:8}", flush=True)
            results.append(dict(settings=labels, creation_bytes=len(init), runtime_bytes=len(code),
                                creation_sha256=digest(init), runtime_sha256=digest(code), totals=totals, **row))
    return dict(profile="two ERC20s with transferable LP shares",
                tools=versions, fork="cancun",
                token_sha256=digest(hexfile(BACKEND / "token.runtime.hex")),
                results=results)


def main():
    if not __debug__:
        raise RuntimeError("Assertions required. Run without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--check", type=Path)
    parser.add_argument("--require-group-win", action="store_true")
    parser.add_argument("--require-call-win", action="store_true",
                        help="require lower deployment and every successful measured call")
    parser.add_argument("--candidate-only", action="store_true", help="execute the emitted pool alone")
    args = parser.parse_args()
    report = run(args.candidate_only)
    if args.check and report != json.loads(args.check.read_text()):
        raise ValueError(f"measurement changed from {args.check}")
    if args.output:
        args.output.write_text(json.dumps(report, indent=2) + "\n")
    if not args.candidate_only:
        compare(report["results"], args.require_group_win, args.require_call_win)


if __name__ == "__main__":
    main()

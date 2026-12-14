"""Exact StableSwap differential tests and Cancun gas accounting."""
import argparse
import json
from pathlib import Path

from compare import compare
from run import MAX, chain, check_gas_schedule, hexfile, isolated, toolchain
from v1 import BACKEND, Chain, EXTRA, SUPPLY, amount, digest, words

META = json.loads((BACKEND / "stable.json").read_text())
SCALE = 10**12
CAP = 2**241
POOL, A, B, C = [f"0x{address:040x}" for address in (257, 30, 40, 50)]
ASSETS = {"A": A, "B": B, "C": C}
UNIT = {A: 1, B: SCALE, C: SCALE}
PAIRS = {f"swap{a}{b}": (i, j, next(k for k in UNIT if k != i and k != j))
         for a, i in ASSETS.items() for b, j in ASSETS.items() if i != j}
ABI = [f"{name}(uint256,uint256)" for name in PAIRS] + [
    "reserves(address)", "adminFees(address)", "totalShares()", "seed(uint256)"]
EVENTS = ["Transfer(address,address,uint256)", "Seed(address,uint256)",
          "Exchange(address,address,address,uint256,uint256,uint256)"]


def boundary(upper, test):
    low = 0
    assert not test(low) and test(upper)
    while upper-low > 1:
        t = (upper+low)//2
        if test(t):
            upper = t
        else:
            low = t
    return upper


def quote(name, reserves, value):
    i, j, k = PAIRS[name]
    x, y, z = reserves[i], reserves[j], reserves[k]
    w = 27*x*y*z
    d = boundary(2*(x+y+z), lambda t: 6000*(x+y+z)*w <= 5999*t*w + t**4)
    u = x+value*UNIT[i]
    v = boundary(d**4, lambda t: 5999*d*(27*u*t*z)+d**4 <= 6000*(u+t+z)*(27*u*t*z))
    gross = max(0, y-v)
    fee = gross//2500
    return (gross-fee)//UNIT[j], fee//2//UNIT[j]


class Profile(Chain):
    def __init__(self, rpc):
        self.rpc = rpc
        self.owner, self.other = rpc.call("eth_accounts")[:2]
        self.ids = {sig.split("(")[0]: rpc.keccak(sig.encode())[:10]
                    for sig in ABI + EXTRA + ["balanceOf(address)"]}
        self.events = {sig.split("(")[0]: rpc.keccak(sig.encode()) for sig in EVENTS}
        self.selectors = {sig: self.ids[sig.split("(")[0]][2:] for sig in ABI}
        assert self.selectors == {item["signature"]: f"{item['selector']:08x}"
                                  for item in META["methods"].values()}

    def state(self, r, fees, shares):
        checks = [(POOL, "totalShares", (), shares)]
        for token, unit in UNIT.items():
            assert r[token] % unit == 0
            balance = r[token]//unit + fees[token]
            checks.extend([(POOL, "reserves", (token,), r[token]),
                           (POOL, "adminFees", (token,), fees[token]),
                           (token, "balanceOf", (POOL,), balance),
                           (token, "balanceOf", (self.owner,), SUPPLY-balance)])
        self.views(checks)

    def nested(self, calls, steps):
        assert len(calls) == len(steps), (calls, steps)
        for actual, (token, pull, n, ok) in zip(calls, steps):
            data = self.data("transferFrom", self.owner, POOL, n) if pull else self.data("transfer", self.owner, n)
            assert actual["type"] == "CALL" and actual["from"] == POOL and actual["to"] == token
            assert int(actual.get("value", "0x0"), 16) == 0 and not actual.get("calls")
            assert actual["input"] == data and ("error" not in actual) == ok, actual
            if ok:
                assert actual["output"] == words(1)

    def fail(self, name, *args, steps=()):
        rc, calls = self.call(POOL, name, *args, success=False)
        self.nested(calls, steps)
        assert not rc["logs"]
        return amount(rc)

    def seed(self, lots):
        q = lots*SCALE
        rc, calls = self.call(POOL, "seed", lots)
        self.nested(calls, [(token, True, q//unit, True) for token, unit in UNIT.items()])
        expected = [self.event(token, "Transfer", [self.owner, POOL], q//unit) for token, unit in UNIT.items()]
        expected.append(self.event(POOL, "Seed", [self.owner], 3*q))
        assert chain.logs(rc) == expected, (rc, expected)
        return amount(rc)

    def swap(self, name, value, r, fees):
        i, j, _ = PAIRS[name]
        paid, admin = quote(name, r, value)
        assert paid
        rc, calls = self.call(POOL, name, value, paid, reply=words(paid))
        self.nested(calls, [(i, True, value, True), (j, False, paid, True)])
        expected = [self.event(i, "Transfer", [self.owner, POOL], value),
                    self.event(j, "Transfer", [POOL, self.owner], paid),
                    self.event(POOL, "Exchange", [self.owner, i, j], value, paid, admin)]
        assert chain.logs(rc) == expected, (rc, expected)
        r[i] += value * UNIT[i]
        r[j] -= (paid+admin) * UNIT[j]
        fees[j] += admin
        return amount(rc)

    def suite(self, init, runtime):
        _, deploy = self.deploy(init, runtime)
        self.rpc.call("anvil_setCode", POOL, "0x" + runtime.hex())
        self.tokens(POOL, UNIT)
        r, fees = dict.fromkeys(UNIT, 0), dict.fromkeys(UNIT, 0)
        self.state(r, fees, 0)
        lots = 10**9
        self.check_abi("seed", lots, target=POOL)
        failures = {"zero": self.fail("seed", 0), "empty": self.fail("swapAB", 1, 1),
                    "overflow": self.fail("seed", MAX)}
        self.approve(C, POOL, 0)
        failures["third"] = self.fail("seed", lots, steps=[(A, True, lots*SCALE, True),
                                    (B, True, lots, True), (C, True, lots, False)])
        self.state(r, fees, 0)
        self.approve(C, POOL, MAX)
        writes = {"seed": self.seed(lots)}
        r = dict.fromkeys(UNIT, lots*SCALE)
        shares = 3*lots*SCALE
        self.state(r, fees, shares)
        self.views([(POOL, view, (addr,), 0) for addr in (0, self.owner, 2**160-1)
                    for view in ("adminFees", "reserves")])
        for method in ("adminFees", "reserves"):
            self.check_abi(method, A, target=POOL)
        self.check_abi("totalShares", target=POOL)
        for method, (i, _, _) in PAIRS.items():
            self.check_abi(method, 10**18//UNIT[i], 1, target=POOL)
        failures["again"] = self.fail("seed", lots)
        failures["dust"] = self.fail("swapAB", 1, 1)
        failures["min"] = self.fail("swapCA", 1, 0)
        for idx, (name, (i, j, _)) in enumerate(PAIRS.items()):
            value = ((idx+1)*10**18 + 11*SCALE)//UNIT[i]
            paid, _ = quote(name, r, value)
            failures[name] = self.fail(name, value, paid+1)
            writes[name] = self.swap(name, value, r, fees)
            self.state(r, fees, shares)
        # Extreme *raw* wire values that cannot succeed still affect whether
        # transferFrom should be attempted. Test both sides of that boundary.
        for name in ("swapAC", "swapBA", "swapCB"):
            i = PAIRS[name][0]
            start = (2**121-r[i]+UNIT[i]-1)//UNIT[i]
            cutoff = (CAP-1)//UNIT[i]+1
            for dx in (start-1,start,cutoff-1,cutoff,MAX):
                paid, _ = quote(name, r, dx)
                assert paid > 0
                self.fail(name, dx, paid, steps=[(i, True, dx, False)])
                self.fail(name, dx, paid+1)
        self.state(r, fees, shares)
        extremes = {}
        with isolated(self.rpc):
            # A deliberately imbalanced but reachable state. The first
            # input exceeds 1e35 normalized units. All calls actually settle.
            balances, accruals = dict(r), dict(fees)
            for method, dx in [("swapBC", SUPPLY-10**12), ("swapAB", 10**22), ("swapCB", 10**9)]:
                extremes[method] = self.swap(method, dx, balances, accruals)
                self.state(balances, accruals, shares)
        reads = {}
        for name, args, value in [("reserves", (A,), r[A]), ("adminFees", (B,), fees[B]),
                                  ("totalShares", (), shares)]:
            rc, calls = self.call(POOL, name, *args, reply=words(value))
            assert not calls and not rc["logs"]
            reads[name] = amount(rc)
        return dict(deploy=deploy, writes=writes, reads=reads, failures=failures, extremes=extremes)


def run(experiment=None):
    versions = toolchain.activate()
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        harness = Profile(rpc)
        creation, runtime = [hexfile(BACKEND / f"stable.{kind}.hex") for kind in ("creation", "runtime")]
        assert digest(creation) == META["creation_sha256"] and digest(runtime) == META["runtime_sha256"]
        variants = {(creation, runtime): ["candidate"]}
        if experiment is not None:
            variants.setdefault(experiment, []).append("experimental")
        for compiler, (init, deployed, selectors) in toolchain.builds("Stable"):
            assert harness.selectors == selectors
            variants.setdefault((bytes.fromhex(init), bytes.fromhex(deployed)), []).append(compiler)
        results = []
        print(f"{'first equivalent config':26} {'init':>5} {'code':>5} {'deploy':>7} "
              f"{'writes':>9} {'reads':>7} {'failures':>8} {'extremes':>8}")
        for (init, code), labels in variants.items():
            with isolated(rpc):
                try:
                    row = harness.suite(init, code)
                except Exception as error:
                    raise RuntimeError(f"measurement failed for {labels}") from error
            totals = {k: sum(row[k].values()) for k in ("writes", "reads", "failures", "extremes")}
            print(f"{labels[0]:26} {len(init):5} {len(code):5} {row['deploy']:7} "
                  f"{totals['writes']:9} {totals['reads']:7} {totals['failures']:8} {totals['extremes']:8}", flush=True)
            results.append(dict(settings=labels, creation_bytes=len(init), runtime_bytes=len(code),
                                creation_sha256=digest(init), runtime_sha256=digest(code), totals=totals, **row))
    return dict(profile="StableSwap, three ERC20, one seed provider, swaps only",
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
    args = parser.parse_args()
    report = run()
    if args.check and report != json.loads(args.check.read_text()):
        raise ValueError(f"measurement changed from {args.check}")
    if args.output:
        args.output.write_text(json.dumps(report, indent=2) + "\n")
    compare(report["results"], args.require_group_win, args.require_call_win)


if __name__ == "__main__":
    main()

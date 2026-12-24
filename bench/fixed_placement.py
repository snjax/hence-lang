"""Reprice automatic block placement and selector histories on Cancun."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import token_mixed as mixed
from test_liquidity_market_evm import exercise
from token_scope_fixture import ScopeTrace

bench, profiles = mixed.bench, mixed.profiles
ROOT = profiles.ROOT
EXAMPLES = ROOT / "examples/fixed"
OUT = ROOT / "bench/results/placement"


class Ledger(ScopeTrace):
    """Count encounters at either router, charge each transaction only once."""

    def __init__(self, rpc, market, token):
        super().__init__(rpc, market, token, "LiquidityMarket", "LiquidityInterleave", False,
                         direct_pulls=True)
        self.roles = {self.client: "client", self.provider: "providers"}
        self.requests = {role: [] for role in self.roles.values()}
        self.prices, self.observed = [], []

    def send(self, tx):
        receipt = self.rpc.send(tx)
        create = "to" not in tx
        name = "deploy" if create else self.roles[self.addresses[tx["to"]]]
        if create:
            # One constructor word for a token, three for a market.
            args = tx["data"][-64 * (3 if len(self.addresses) == 3 else 1):]
            tx = dict(tx, data="0x" + args)
        self.observed.append((tx, receipt["contractAddress"], receipt["status"], bench.chain.logs(receipt)))
        self.prices.append((name, int(receipt["gasUsed"], 16)))
        return receipt

    def trace(self, frame, *, direct=False):
        if frame["type"] in ("CALL", "STATICCALL"):
            role = self.roles[self.addresses[frame["to"]]]
            request = {"from": frame["from"], "data": frame["input"], "value": frame.get("value", "0x0")}
            self.requests[role].append(request)
            self.observed.append((frame["type"], frame["to"], request, frame.get("output"), frame.get("error")))
        super().trace(frame, direct=direct)


def collect(market, token):
    with bench.chain.anvil() as rpc:
        bench.check_gas_schedule(rpc)
        record = Ledger(rpc, market, token)
        exercise(record, market, token, history_only=True, interleave=True)
        record.fixtures(EXAMPLES, False)
    return record


def hence(action, source, folder, engine, *args):
    subprocess.run([sys.executable, "-B", ROOT / "scripts/hence_alpha.py", action, source, folder,
                    "--engine", engine, "--trust", "native", *args], cwd=ROOT, check=True)


def tokens(tmp, report):
    strict = json.loads((profiles.STRICT / "inputs.json").read_bytes())
    baseline = json.loads((mixed.OUT / "inputs.json").read_bytes())
    assert bench.toolchain.activate() == strict["tools"]
    scope = tmp / "scope.json"
    scope.write_text(mixed.combined_scope({
        "strict": dict(requests=profiles.REQUESTS.read_text()),
        "positive": dict(requests=(mixed.OUT / "positive.json").read_text())}))
    assert bench.digest(scope.read_bytes()) == baseline["scope_requests_sha256"]
    for zero in (0, 20):
        for forecast in ("uniform", "history"):
            folder = tmp / f"token-{forecast}{zero}"
            extra = ["--place-methods", "--call-history", profiles.REQUESTS] if forecast == "history" else []
            hence("certify", profiles.SOURCE, folder, "fixed", "--allow-constructor-suffix",
                "--expected-calls", "50", "--zero-transfer-percent", str(zero), "--direct-entry",
                "--mixed-jumps", "--compact-debits", "--fuse-widths", "--compact-indexed",
                "--compact-pairs", "--pair-scope", scope, *extra)
            init, rt, info = bench.fixed_image(folder / "package", True)
            assert all(info[k] == strict[k] for k in ("source_sha256", "abi", "assumptions_sha256"))
            assert mixed.direct(rt)
            profiles.check_package(folder, init, rt, strict)
            for series, trial in mixed.receipts(init, rt, strict).items():
                assert trial["history"] == baseline["histories"][series]
                prices = trial["costs"]
                assert prices[0] + prices[-2] == prices[-1]
                report.append([series + str(zero), forecast, len(rt), 0,
                               prices[0], prices[-2], prices[-1], bench.digest(rt), "-"])


def projects(tmp, report):
    spec = json.loads((EXAMPLES / "MarketCompact.json").read_bytes())
    for field in ["client", "providers", "rules", "peerScope"]:
        spec[field] = str(EXAMPLES / spec[field])
    spec["optimization"]["providers"]["compactPairs"] = True
    history = None
    observations = None
    for forecast in ("uniform", "placed", "history"):
        folder = tmp / forecast
        if forecast != "uniform":
            for role, rows in history.items():
                spec["optimization"][role]["placeMethods"] = True
                if forecast == "history":
                    file = tmp / f"{role}.history.json"
                    file.write_text(json.dumps(rows))
                    spec["optimization"][role]["callHistory"] = file.name
        source = tmp / f"{forecast}.json"
        source.write_text(json.dumps(spec))
        hence("build", source, folder, "project")
        proof = json.loads((folder / "Linked.lean.trust.json").read_bytes())
        assert proof["sourceProofSHA256"] == bench.digest((folder / "Linked.lean").read_bytes())
        assert proof["theorem"] == "Hence.Request.delivered"
        assert {row["provider"] for row in proof["additional"]} == {"native_decide"}
        market = folder / "client"
        token = folder / "provider1"
        record = collect(market, token)
        if history is None:
            history, observations = record.requests, record.observed
            assert len(history["client"]) == 41 and len(history["providers"]) == 130
        assert history == record.requests and observations == record.observed
        assert sum(k == "deploy" for k, _ in record.prices) == 4 and len(record.prices) == 63
        deployment = sum(g for k, g in record.prices if k == "deploy")
        total = sum(g for _, g in record.prices)
        rt, client = (profiles.hexfile(f / "runtime.hex") for f in (token, market))
        report.append(["linked", forecast, len(rt), len(client),
                       deployment, total - deployment, total, bench.digest(rt), bench.digest(client)])


def measure(tmp):
    rows = [["scenario", "forecast", "token_B", "market_B", "deploy", "calls", "total",
             "token_sha256", "market_sha256"]]
    tokens(tmp, rows)
    projects(tmp, rows)
    return bench.tsv(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        parser.error("enable assertions")
    with TemporaryDirectory() as folder:
        result = measure(Path(folder))
    out = OUT / "gas.tsv"
    if args.write:
        OUT.mkdir(exist_ok=True)
        out.write_text(result)
    else:
        assert out.read_text() == result
    print(result)


if __name__ == "__main__":
    main()

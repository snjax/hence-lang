"""CLI coverage and optional end-to-end package replay from outside the checkout."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from protocol_package import PROTOCOLS, ROOT, suffix_independence
from test_three_pool_rebuild import check_linked_claims, images
import verify_market as market
import verify_three_pool as three


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--round-trip", choices=PROTOCOLS, action="append", default=[])
    parser.add_argument("--specialize", choices=["three-pool", "three-pool-linked"],
                        help="build and replay a pool with the lpRate formula from ThreePool.hence")
    opts = parser.parse_args()
    with TemporaryDirectory() as tmp:
        cwd = Path(tmp)

        def hence(*args, reject=None):
            result = subprocess.run([sys.executable, "-B", ROOT / "scripts/hence_alpha.py", *args],
                                    cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            if reject:
                assert result.returncode and reject in result.stdout, result.stdout
            elif result.returncode:
                raise AssertionError(result.stdout)
            return result.stdout

        original = ROOT / "examples/historical"
        history_file = original / "Exchange.history.json"
        pool = ROOT / "Hence/DSL/ThreePool"
        edited = cwd / "edited"
        edited.mkdir()
        for name, data in market.read(original, market.SOURCES).items():
            if name == "ExchangeActions.hence":
                data = data.replace(b"addLiquidity", b"issueUnits").replace(b"removeLiquidity", b"redeemUnits")
                data = data.replace(b"factory != zero && token != zero && msg.value >= 1000000000",
                                    b"msg.value > 255 && token != zero && factory != zero && token != zero")
                # Check optimized runs after registry, reserve and price reads.
                for test in (b"registered == self", b"tokens >= minTokens", b"amount <= maxTokens"):
                    assert b"require " + test in data
                    data = data.replace(b"require " + test, b"require " + test + b" && " + test)
            (edited / name).write_bytes(data)
        cases = {"market": (original, 34, "Market.Delivery"),
                 "market-factory": (original, 34, "Market.ModelDelivery+AtomicFactory.AllCreates+FactoryHistory.Supports"),
                 "three-pool-linked": (pool, 38, "ThreePool.Linked+Lifetime+TotalWithChecks"),
                 "three-pool": (pool, 38, "ThreePool.Lifetime+TotalWithChecks"),
                 "market-slices": (edited, 34, "market-linked-slices")}
        hence("build", edited, "bad", "--engine", "market", reject="reference ExchangeActions.hence")
        hence("build", edited, "bad", "--engine", "market", "--history", history_file,
            reject="--history requires --engine market-slices")
        hence("build", edited, "bad", "--engine", "market-slices", reject="requires --trust native")
        hence("verify", edited, "bad", "--engine", "market-slices", "--trust", "z3", reject="requires --trust native")
        hence("build", pool, "bad", "--engine", "three-pool", "--trust", "native", reject="kernel replay only")
        hence("build", original, "bad", "--engine", "market", "--expected-calls", "0", reject="unsupported")
        hence("build", original, edited, "--engine", "market", reject="new package directory")
        hence("build", pool, "bad", "--engine", "three-pool-linked", reject="requires --trust native")
        assert not (cwd / "bad").exists()
        print("Rejected eight profile, source, flag and output mismatches", flush=True)
        variant = cwd / "pool"
        variant.mkdir()
        for name, data in market.read(pool, three.SOURCES).items():
            (variant / name).write_bytes(data)
        recurrences = market.read(three.FORMULAS / "factored", three.RECURRENCES)
        for name, data in recurrences.items():
            (variant / name).write_bytes(data)
        assert "get_virtual_price" in hence("explain", variant, "--engine", "three-pool")
        (variant / "Reserve.hence").write_bytes(recurrences["Reserve.hence"].replace(b"255", b"254"))
        hence("explain", variant, "--engine", "three-pool-linked", reject="Different iteration in Reserve.hence")
        (variant / "Invariant.hence").write_bytes(b"")
        hence("explain", variant, "--engine", "three-pool", reject="Invalid solver in Invariant.hence")
        print("Checked both selected recurrences before listing the ABI", flush=True)
        rule = original / three.RATE
        expected = rule.read_bytes()
        changed = cwd / three.RATE
        flags = ["--engine", opts.specialize or "three-pool-linked"]
        explanation = hence("explain", rule, *flags)
        assert "Internal lpRate(fee) = fee * 301 / 800" in explanation
        assert "maxFee = 5000000000, maxAdminFee = 10000000000, adminDelay = 259200" in explanation
        changed.write_bytes(expected.replace(b"301 / 800", b"(300 + 1) / (8 * 100)"))
        assert hence("explain", changed, *flags) == explanation
        expr = b"= fee * 301 / 800"
        changed.write_bytes(expected.replace(expr, b"= (300 + 1) * fee / (8 * 100)"))
        assert hence("explain", changed, *flags) == explanation
        block = b"{ let base = 300 let k = base + 1 let d = 8 * 100 return fee * k / d }"
        assert expr in expected
        changed.write_bytes(expected.replace(expr, block))
        assert hence("explain", changed, *flags) == explanation
        public = explanation.split("Methods  ")[1].strip().split(", ")
        assert len(public) == 38 and "lpRate" not in public
        policy = hence("explain", original / "ThreePoolPolicy.hence", *flags)
        assert "maxFee = 3000000, maxAdminFee = 7000000000, adminDelay = 172800" in policy
        assert policy.split("Methods  ")[1].strip().split(", ") == public
        assert "Reserve multipliers [1, 1000000000000, 1000000000000]" in policy
        for decimals, scale in (("0", 10**18), ("4 + 4", 10**10), ("18", 1)):
            changed.write_bytes(expected.replace(b"{", f"{{ const pairedDecimals = {decimals} ".encode()))
            result = hence("explain", changed, *flags)
            assert f"Reserve multipliers [1, {scale}, {scale}]" in result
            assert result.split("Methods  ")[1].strip().split(", ") == public
        for declaration, reason in (
            (b"pairedDecimals = 19", "pairedDecimals must be at most 18"),
            (b"pairedDecimals = 3 - 5", "undefined constant"),
            (b"pairedDecimals = 3 / 0", "undefined constant"),
            (b"pairedDecimals = 8 const pairedDecimals = 6", "duplicate constant"),
            (b"maxFees = 1", "unknown governance constant"),
            (b"maxFee = 3 const maxFee = 4", "duplicate constant"),
            (b"adminDelay = 0", "positive adminDelay"),
            (b"adminDelay = 3 - 5", "undefined constant"),
            (b"maxAdminFee = 3 / 0", "undefined constant"),
            (b"maxFee = 10000000001", "fee denominator"),
            (b"maxAdminFee = 10000000001", "fee denominator"),
        ):
            changed.write_bytes(expected.replace(b"{", b"{ const " + declaration + b" "))
            hence("explain", changed, *flags, reject=reason)
        print("Checked proposal limits, unchanged ABI and malformed constants", flush=True)
        views = original / "ThreePoolViews.hence"
        more = hence("explain", views, *flags).split("Methods  ")[1].strip().split(", ")
        assert more == public + ["deadline", "lp", "paused"]
        actions = original / "ThreePoolActions.hence"
        extra = hence("explain", actions, *flags).split("Methods  ")[1].strip().split(", ")
        assert extra == public + ["postpone_fee", "defer_owner", "deadline"]
        changed.write_bytes(expected.replace(b"}", b"external view token() = token }"))
        assert hence("explain", changed, *flags).split("Methods  ")[1].strip().split(", ") == public + ["token"]
        for new, reason in (
            (b"external view x() = sender", "unbound name sender"),
            (b"external view fee() = token", "duplicate method"),
            (b"external view x() = fee external view x() = token", "duplicate method"),
            (b"external view x() = fee + 1", "expected a scalar view"),
        ):
            changed.write_bytes(expected.replace(b"}", new + b" }"))
            hence("explain", changed, *flags, reject=reason)
        print("Checked the exact ABI of three additional views and four malformed edits", flush=True)
        if flags[-1] == "three-pool-linked":
            flags += ["--trust", "native"]
        for old, new, reason in (
            (b"800", b"0", "positive denominator"),
            (b"301", str(2**256).encode(), "literal outside checked range"),
            (b"301", b"(" + str(2**256 - 1).encode() + b" + 1)", "valid checked constants"),
            (b"301", b"(0 - 1)", "valid checked constants"),
            (b"800", b"(1 / 0)", "valid checked constants"),
            (b"301", b"(0 * fee)", "valid checked constants"),
            (b"lpRate", b"other", "internal rule"),
            (expr, b"{ let fee = 3 return fee * 301 / 800 }", "fresh local binding"),
            (expr, b"{ let z = 1 / 0 return fee * 301 / 800 }", "unused local binding"),
            (b"fee * 301 / 800", b"fee / 800 * 301", "multiplied and divided"),
            (expr, b"= 301 * (fee / 800)", "multiplied and divided"),
            (b"}", b"checked x(fee: Nat) = fee * 3 / 8 }", "two parameters"),
        ):
            assert expected.count(old) == 1
            changed.write_bytes(expected.replace(old, new))
            hence("build", changed, "bad", *flags, reject=reason)
            assert not (cwd / "bad").exists()
        print("Checked lpRate folding, reserve units, ABI and invalid source edits", flush=True)
        if opts.specialize:
            package = cwd / "specialized"
            built = json.loads(hence("build", rule, package, *flags).splitlines()[-1])
            assert built["lpRate"] == {"numerator": 301, "denominator": 800}
            assert built["sha256"] == {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                                       for p in package.iterdir()}
            assert (package / three.RATE).read_bytes() == expected
            deployed = market.read(package, market.IMAGES)
            for key, data in zip(market.IMAGES, market.images(deployed), strict=True):
                assert data != images(ROOT)[key]
            abi = json.loads((package / "abi.json").read_bytes())
            assert [e["name"] for e in abi if e["type"] == "function"] == public
            changed.write_bytes(expected.replace(b"301", b"302"))
            hence("verify", changed, package, *flags, reject="Packaged DSL differs")
            replayed = json.loads(hence("verify", rule, package, *flags).splitlines()[-1])
            assert built == replayed
            print("Replayed the new pool and rejected a mismatched fee formula", flush=True)
        for engine, (source, count, scope) in cases.items():
            flags = ["--engine", engine]
            explanation = hence("explain", source, *flags)
            methods = explanation.split("Methods  ")[1].strip().split(", ")
            assert len(methods) == count + (source != pool)
            if source == edited:
                assert "PARTIAL" in explanation and "storage history" in explanation
                assert {"issueUnits", "redeemUnits"} <= set(methods)
                assert set(methods).isdisjoint({"addLiquidity", "removeLiquidity"})
            linked = engine == "three-pool-linked"
            native = source == edited or linked or engine == "market-factory"
            if native:
                flags.extend(["--trust", "native"])
            if engine not in opts.round_trip:
                continue
            if source == edited:
                flags.extend(["--history", history_file])
            folder = cwd / engine
            checked = None
            for command in ("build", "verify"):
                out = hence(command, source, folder, *flags)
                report = json.loads(out.splitlines()[-1])
                assert report["scope"] == scope
                if engine in ("market", "three-pool", "three-pool-linked"):
                    module = "GatedService" if engine == "market" else "FixedEntry"
                    assert report["suffixIndependence"] == suffix_independence(f"IR.{module}.TailIndependent")
                if source == pool:
                    assert report["reserveMultipliers"] == [1, 10**12, 10**12]
                    assert report["lpRate"] == {"numerator": 3, "denominator": 8}
                    assert (folder / three.RATE).read_bytes() == (pool / three.RATE).read_bytes()
                assert report["trust"]["policy"] == ("native" if native else "kernel")
                assert report["sha256"] == {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                                            for p in folder.iterdir()}
                if source == edited:
                    coverage = report["coverage"]
                    assert coverage["replayed"] == dict(
                        sha256=hashlib.sha256(history_file.read_bytes()).hexdigest(),
                        requests=5, verifierFuel=2048, source="ledgerBeforeCreate", includesReverts=True)
                    assert any("Candidate.historyAccepted." in a["name"] for a in report["trust"]["additional"])
                    assert coverage["initialPayment"] == {"comparison": ">", "amount": 255, "effectiveMinimum": 256}
                    history = coverage["storageHistory"]
                    assert history["journal"]["carries"] == "fullReversibleJournal"
                    assert history["journal"]["credit"] == "beforeEntry"
                    assert history["active"]["activation"] == "constructorPostState"
                    assert not history["active"]["childResultAssumed"]
                    flight = history["active"]["preflight"]
                    assert flight["theorem"] == "verifyBatch" and not flight["assumesReceipts"]
                    assert flight["separation"] == "distinctComputedSlots"
                    per_frame = history["active"]["perFrameCoverage"]
                    assert len(per_frame["local"]) == 12
                    assert len(set(per_frame["preCall"]["signatures"])) == 19
                    assert "receive()" in per_frame["preCall"]["signatures"]
                    assert per_frame["dynamic"]["exhausted"] == "inconclusive"
                    assert per_frame["dynamic"]["fuel"] == "verifierOnly"
                    assert history["execution"]["inputs"] == "framesWithoutReceipts"
                    assert "completedChildIfLaunched" in history["execution"]["requires"]
                    lp = {"issueUnits(uint256,uint256,uint256)", "redeemUnits(uint256,uint256,uint256,uint256)"}
                    assert set(history["liquidityTransitions"]) == lp
                    refusals = coverage["liquidityRefusals"]
                    assert refusals["scope"] == "beforeFirstInteraction"
                    assert set(refusals["sourceDemands"]) == lp
                    assert sorted(refusals["sourceDemands"].values()) == [5, 7]
                    success = history["successfulCalls"]
                    assert set(success["liquiditySettlement"]) == lp
                    assert len(success["returnBytes"]) == len(methods)
                    assert set(success["programAdmits"]) == set(success["returnBytes"])
                    assert "receive()" in success["programAdmits"]
                    assert "receive()" in history["swapsPreservingStorage"]
                    assert not any(coverage[key] for key in ("lifetime", "completeFailureCoverage"))
                    assert coverage["sufficientGasForCalls"]
                    assert set(coverage["liquidityFrameGas"]["sufficient"]) == lp
                if linked:
                    check_linked_claims(report["trust"], native_images=True)
                    lp, token = [hashlib.sha256(bytes.fromhex((ROOT / "backend" / f"{name}.runtime.hex")
                                 .read_text().strip().removeprefix("0x"))).hexdigest() for name in ("curve_lp", "token")]
                    assert report["runtimeSHA256"] == {"lp": lp, "coins": [token] * 3}
                assert checked is None or checked == report
                checked = report
                if engine == "market-factory":
                    assert "Factory  getExchange, createExchange" in explanation
                abi = json.loads((folder / ("exchange.abi.json" if engine == "market-factory" else "abi.json")).read_bytes())
                assert [e["name"] for e in abi if e["type"] == "function"] == [m for m in methods if m != "receive()"]
                assert any(e["type"] == "receive" for e in abi) == ("receive()" in methods)
                print(command, engine, len(methods), scope, flush=True)
            if linked:
                hence("verify", source, folder, "--engine", "three-pool", reject="Unexpected package contents")
                for name in ("curve_lp.runtime.hex", "token.runtime.hex"):
                    peer = folder / name
                    data = peer.read_bytes()
                    peer.write_bytes(b"0x00\n")
                    hence("verify", source, folder, *flags, reject="native_decide")
                    peer.write_bytes(data)
                print("Rejected two different token runtimes and a weaker profile", flush=True)
            (folder / "Certificate.lean").write_text("unused")
            hence("verify", source, folder, *flags, reject="Unexpected package contents")
        print("Protocol selection and ABI checks passed")


if __name__ == "__main__":
    main()

"""Change Market semantics, record both deployments and recheck the linked binaries."""
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

import service_receipts
import verify_market as market
from protocol_package import ROOT
from test_hence_gas import hence
from test_hence_market import edits


def main():
    if not __debug__:
        raise ValueError("requires assertions")
    # The hint must skip PUSH data and fall back to the original entry conditions
    # when delegation or a large allocation prevents discharging them globally.
    candidate = service_receipts.funding_candidate
    assert candidate([(b"", bytes([0x60, 0xf4]))], {"x": 2**256 - 1})
    assert not candidate([(b"", bytes([0x60, 0xf4, 0xf4]))], {"x": 1})
    assert not candidate([(b"", b"")], {"x": 2**256 - 1, "y": 1})
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        source, package, history = work / "src", work / "pkg", work / "history"
        source.mkdir()
        files = edits(market.read(ROOT / "examples/historical", market.SOURCES))
        for name, content in files.items():
            (source / name).write_bytes(content)
        # Record from untrusted output first. The public CLI will independently
        # compile the sources again and check both images against the recording.
        market.compile_images(files, export=True)
        for name in market.IMAGES:
            (work / name).write_bytes(files[name])
        subprocess.run([sys.executable, "-B", ROOT / "bench/v1_market_history.py",
                        "--package", work, "--minimum-initial", "7000000001",
                        "--output", history], check=True, cwd=work)
        report = hence(work, "build", source, package, "--engine", "market-slices", "--trust", "native",
                     "--replay", history, "--compare")
        for name in market.IMAGES:
            assert (package / name).read_bytes() == files[name]
        assert report["scope"] == "market-linked-slices"
        replay = report["replay"]
        assert replay["certificateSHA256"] == report["trust"]["sourceProofSHA256"]
        assert (replay["transactions"], replay["nested"]) == (173, 188)
        assert report["coverage"]["networks"]["requests"] == "arbitrary"
        universal = replay["serviceNetwork"]["interleaved"]["universal"]
        assert universal["theorem"] == "Market.Replay.Universal"
        assert universal["tokens"] == ["tokenA", "tokenB"]
        assert universal["admission"] == dict(theorem="ServiceRoots.Decides",
            check="ServiceRoots.admission", workloadAccepted=True, inputs=168,
            checkedInputs="Market.Replay.CheckedInputs")
        networks = report["coverage"]["networks"]
        assert "Exchange.Ambient.Valid" in networks["inputs"]
        assert networks["funded"] == dict(theorem="Market.Replay.FundedDeployments",
                                           inputs=["Request.payable", "directEntry", "Coverage.Ordinary"],
                                           additional=["Funds.total < EVM.modulus", "Funds.noDelegate"])
        assert universal["funded"] == dict(theorem="Market.Replay.Funded", conditions="coverage.networks.funded",
                                           checked="Market.Replay.fundingCheck", balances="afterCreatePrefix")
        assert any(".networkDelivery." in item["name"] and "fundingCheck" in item["claim"]
                   for item in report["trust"]["additional"])
        book = replay["serviceNetwork"]["interleaved"]["book"]
        assert book["theorem"] == "Market.Replay.Book.Certified"
        assert book["workloadAccepted"] and not book["conflictFallback"]
        assert any(".networkDelivery." in item["name"] and "Book.check" in item["claim"]
                   for item in report["trust"]["additional"])
        policy = replay["serviceNetwork"]["interleaved"]["projection"]
        assert policy["theorem"] == "Market.Replay.Automatic" and policy["inputs"] == 168
        comparison = replay["comparison"]
        assert comparison["differences"] == [172, 173]
        assert comparison["deploy"]["count"] == 5 and comparison["calls"]["count"] == 166
        print("Changed issuance threshold checked against new receipts. V1 comparison stops before 172.")


if __name__ == "__main__":
    main()

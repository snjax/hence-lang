"""Change Market semantics, record both deployments and recheck the linked binaries."""
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

import verify_market as market
from protocol_package import ROOT
from test_fem_gas import fem
from test_fem_market import edits


def main():
    if not __debug__:
        raise ValueError("requires assertions")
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
        report = fem(work, "build", source, package, "--engine", "market-slices", "--trust", "native",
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
        policy = replay["serviceNetwork"]["interleaved"]["projection"]
        assert policy["theorem"] == "Market.Replay.Automatic" and policy["inputs"] == 168
        comparison = replay["comparison"]
        assert comparison["differences"] == [172, 173]
        assert comparison["deploy"]["count"] == 5 and comparison["calls"]["count"] == 166
        print("Changed issuance threshold checked against new receipts. V1 comparison stops before 172.")


if __name__ == "__main__":
    main()

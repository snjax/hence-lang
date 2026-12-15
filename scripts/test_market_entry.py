"""Exercise the six-file partial verifier with a non-reference DSL source."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import verify_market_entry as entry

package = entry.package


def reject(action, reason):
    try:
        action()
    except (ValueError, SystemExit) as exc:
        if reason in str(exc):
            return
        raise
    raise AssertionError(f"accepted a case that should have failed with {reason}")


def main():
    with TemporaryDirectory() as tmp:
        source = Path(tmp) / "requested"
        source.mkdir()
        folder = Path(tmp) / "shipment"
        texts = package.read(entry.replay.DEFAULT.parent, package.SOURCES)
        for name, text in texts.items():
            if name == "ExchangeActions.fem":
                text = text.replace(b"addLiquidity", b"issueUnits").replace(
                    b"amount <= maxTokens && minted >= minLiquidity", b"minted > minLiquidity")
            (source / name).write_bytes(text)
        report = entry.run(source, folder, export=True)
        assert report["scope"] == "entry-local-quote-direct-payout-factory-routed-limits-and-lp-slices"
        trust = report["trust"]
        assert trust["policy"] == "native" and trust["theorem"] == "FormalEVM.Request.delivered"
        assert all(item["provider"] == "native_decide" for item in trust["additional"])
        names = {item["name"].split(".")[2] for item in trust["additional"]}
        assert {"prices", "quoteRoute0", "quoteRoute1", "quoteRoute2", "quoteRoute3"} <= names
        assert {"payout", "payEth", "routed", "peerTests1_block0", "hop7_jump"} <= names
        assert {"peerQuote", "factoryLookup", "routedLimit0_block0", "routedLimit1_block0", "reserveHop_bytes"} <= names
        assert {"priceInputs", "priceLimits", "direct", "reserves", "trade0_block0", "trade7_block1", "receiveGuard_block0"} <= names
        assert set(report["sha256"]) == package.FILES
        files = package.load(source, folder)
        # The route certificate alone has the same native facts. Check that
        # the independent goal requires execution of the entire quote.
        expected, _ = entry.request(files, report["intrinsic"], report["deployment"])
        assert "IR.Auto.ServiceQuotes.Execution actions" in expected
        assert "IR.Auto.ServiceTrades.Execution actions" in expected
        assert "IR.Auto.ServicePriceLimits.Certificate body" in expected
        assert "IR.Auto.ServicePayout.Certificate body" in expected
        assert "IR.Auto.ServicePayEth.Certificate body" in expected
        assert "IR.Auto.ServiceRoutes.Certificate actions" in expected
        assert "IR.Auto.ServiceFind.Certificate body" in expected
        assert "IR.Auto.ServicePeerQuote.Certificate body" in expected
        assert "body adds removes addPc collect issued" in expected
        assert "removePc refund (IR.GatedBucket.rejectPC plan)" in expected
        methods = [row["name"] for row in json.loads(files["abi.json"]) if row["type"] == "function"]
        assert len(methods) == 34 and "issueUnits" in methods and "addLiquidity" not in methods
        assert entry.run(source, folder) == report
        print("Verified the modified six-file Market package twice", flush=True)

        reject(lambda: package.load(entry.replay.DEFAULT.parent, folder), "Requested source differs")
        proof = folder / "Certificate.lean"
        proof.write_text("invalid")
        reject(lambda: package.load(source, folder), "Unexpected package contents")
        proof.unlink()
        for name in package.IMAGES:
            data = files[name]
            byte = bytes.fromhex(data[-3:-1].decode("ascii"))[0] ^ 1
            broken = data[:-3] + f"{byte:02x}\n".encode("ascii")
            reject(lambda: entry.regenerate({**files, name: broken}, export=False),
                   "images differ from recompilation")

        changed = {**files, "abi.json": b"[]"}
        reject(lambda: entry.certify(changed), "ABI differs from the independent specification")
        print("Rejected different sources, a proof in the shipment, both byte changes and another ABI")


if __name__ == "__main__":
    main()

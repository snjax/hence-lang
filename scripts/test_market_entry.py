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
        assert report["scope"] == "entry-getters-quote-and-lp-slices"
        assert report["trust"]["policy"] == "native"
        assert report["trust"]["additional"]
        assert set(report["sha256"]) == package.FILES
        files = package.load(source, folder)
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

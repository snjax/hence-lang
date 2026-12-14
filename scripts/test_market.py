"""Exercise an independent receipt check and reject altered delivery data."""
from pathlib import Path
from tempfile import TemporaryDirectory

import verify_market as market


def rejected(action, marker):
    try:
        action()
    except (ValueError, SystemExit) as exc:
        if marker not in str(exc):
            raise
    else:
        raise AssertionError(f"Expected rejection containing {marker!r}")


def altered(file):
    if file.endswith(".hex"):
        return lambda data: data[:2] + (b"01" if data[2:4] == b"00" else b"00") + data[4:]
    return lambda data: data.replace(b"external", b"internal", 1)


def main():
    source = market.ROOT / "examples/historical"
    with TemporaryDirectory(dir=market.ROOT / ".work") as tmp:
        folder = Path(tmp) / "Market"
        files = market.export(source, folder)
        if files != market.load(source, folder):
            raise AssertionError("Package did not round-trip")
        for name in (*market.SOURCES, *market.IMAGES):
            data = altered(name)(files[name])
            if data == files[name]:
                raise AssertionError(f"Control did not mutate {name}")
            # Pass changes through Lean too, even if the outer check would catch them.
            if name in market.SOURCES:
                (folder / name).write_bytes(data)
                rejected(lambda: market.load(source, folder), "Requested source differs")
                (folder / name).write_bytes(files[name])
            rejected(lambda: market.certify({**files, name: data}), "Type mismatch")
            print(f"Lean rejected {name}", flush=True)
        rejected(lambda: market.certify({**files, "abi.json": b"[]"}), "ABI differs")
        (folder / "Certificate.lean").write_text("unexpected")
        rejected(lambda: market.load(source, folder), "Unexpected package contents")
        print("Rejected ABI change and extraneous module")


if __name__ == "__main__":
    main()


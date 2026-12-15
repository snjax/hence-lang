"""Exercise the independent ThreePool package verifier and its rejection paths."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse

import verify_three_pool as pool
from test_market import rejected


def controls(package):
    files = pool.load(pool.APPROVED, package)
    for name, old, new in (
        ("creation.hex", b"9111600b57", b"9110600b57"),
        ("runtime.hex", b"0x5f5c", b"0x5f5b"),
    ):
        changed = files[name].replace(old, new, 1)
        if changed == files[name]:
            raise AssertionError(f"Control did not mutate {name}")
        rejected(lambda: pool.certify({**files, name: changed}), "decide")
        print(f"Lean rejected {name}", flush=True)
    # Bypass the inventory comparison and exercise the statement itself.
    for name in pool.RECURRENCES:
        bad = files[name].replace(b"255", b"254", 1)
        assert bad != files[name]
        rejected(lambda: pool.certify({**files, name: bad}), "decide")
        print(f"Lean rejected a changed iteration limit in {name}", flush=True)
    rejected(lambda: pool.certify({**files, "abi.json": b"[]"}), "ABI differs")
    with TemporaryDirectory(dir=pool.verify.WORK) as tmp:
        folder = Path(tmp)
        for name, data in files.items():
            (folder / name).write_bytes(data)
        for name in (*pool.SOURCES, *pool.RECURRENCES):
            (folder / name).write_bytes(files[name] + b"\n")
            rejected(lambda: pool.load(pool.APPROVED, folder), "Packaged DSL differs")
            (folder / name).write_bytes(files[name])
        (folder / "Certificate.lean").write_text("unexpected")
        rejected(lambda: pool.load(pool.APPROVED, folder), "Unexpected package contents")
    print("Rejected altered ABI, source changes and extraneous module", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", nargs="?", type=Path)
    args = parser.parse_args()
    pool.verify.WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=pool.verify.WORK) as tmp:
        package = args.package or Path(tmp) / pool.LABEL
        pool.run(pool.APPROVED, package, export=args.package is None)
        controls(package)


if __name__ == "__main__":
    main()

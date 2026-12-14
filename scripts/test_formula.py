"""Negative controls for the proof consumer using a previously certified formula."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import verify


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("source", type=Path)
    cli.add_argument("package", type=Path)
    args = cli.parse_args()
    source, bundle = args.source.read_bytes().decode("utf-8"), verify.read(args.package)
    with TemporaryDirectory(dir=verify.WORK) as tmp:
        verify.check(source, bundle, Path(tmp))
    variants = {"spelling": bundle}
    for key in ("successFrame", "inlinePeak", "inlineGas", "deployment"):
        meter = json.loads(bundle["meter.json"])
        meter[key] -= 1
        variants[key] = dict(bundle, **{"meter.json": json.dumps(meter)})
    for key in ("runtime.hex", "creation.hex", "inline.hex"):
        data = bytearray.fromhex(bundle[key])
        data[-1] ^= 1
        variants[key] = dict(bundle, **{key: data.hex()})

    def reject(key):
        with TemporaryDirectory(dir=verify.WORK) as tmp:
            try:
                verify.check(source + "\n" if key == "spelling" else source, variants[key], Path(tmp))
            except SystemExit as error:
                if "Request.lean:" in str(error) and (
                        "mismatch" in str(error).lower() or
                        key == "spelling" and "is false" in str(error).lower()):
                    print(f"Rejected {key} at the independent Lean boundary")
                    return
                raise
            raise AssertionError(f"accepted altered {key}")

    with ThreadPoolExecutor(max_workers=2) as workers:
        list(workers.map(reject, variants))


if __name__ == "__main__":
    main()

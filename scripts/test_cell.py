"""Negative controls for independent verification of a stateful formula."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import verify
import verify_cell


def controls(source, package):
    for key in ("runtime.hex", "creation.hex", "inline.hex"):
        data = bytearray.fromhex(package[key])
        data[-1] ^= 1
        yield key, source, {**package, key: data.hex()}

    for key in json.loads(package["meter.json"]):
        meter = json.loads(package["meter.json"])
        if key == "layout":
            continue
        else:
            meter[key] ^= 1
        yield key, source, {**package, "meter.json": json.dumps(meter)}

    abi = json.loads(package["abi.json"])
    abi[0]["stateMutability"] = "payable"
    yield "abi.json", source, {**package, "abi.json": json.dumps(abi)}

    changed, count = re.subn(r"^(\s*let\s+\w+\s*=\s*)([^\n]+)$", r"\1(\2) + 1", source,
                             count=1, flags=re.M)
    if count != 1:
        raise AssertionError("Expected a one-line let binding in this example")
    yield "formula", changed, package


def check(source, package):
    with TemporaryDirectory(dir=verify.WORK) as tmp:
        verify_cell.check(source, package, Path(tmp))


def reject(control):
    key, source, package = control
    try:
        check(source, package)
    except SystemExit as error:
        detail = str(error)
        if key == "abi.json":
            if "ABI differs" not in detail:
                raise
        elif "Request.lean:" not in detail or not any(
                msg in detail.lower() for msg in ("mismatch", "decide' proved", "is false")):
            raise
        print(f"Rejected altered {key}")
        return
    raise AssertionError(f"accepted altered {key}")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("source", type=Path)
    cli.add_argument("package", type=Path)
    args = cli.parse_args()
    verify.WORK.mkdir(exist_ok=True)
    source, package = args.source.read_text(), verify.read(args.package)
    check(source, package)
    with ThreadPoolExecutor(max_workers=2) as workers:
        list(workers.map(reject, controls(source, package)))


if __name__ == "__main__":
    main()

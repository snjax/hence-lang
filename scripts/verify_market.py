"""Replay the full Exchange certificate against external .fem sources and two literal images."""
import argparse
import hashlib
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import lake_build
import verify

ROOT = verify.ROOT
SOURCES = ("LiquidityToken.fem", "Exchange.fem", "ExchangeActions.fem")
IMAGES = ("creation.hex", "runtime.hex")
FILES = {*SOURCES, *IMAGES, "abi.json"}


def bounded(path, limit):
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"Expected a regular file for {path.name}")
    with path.open("rb") as stream:
        data = stream.read(limit + 1)
    if len(data) > limit:
        raise ValueError(f"Oversized {path.name}")
    return data


def read(folder, names):
    return {name: bounded(folder / name, 100000) for name in names}


def images(files):
    for name, limit in zip(IMAGES, (49152, 24576)):
        data = files[name]
        if len(data) > 2*limit+3 or not re.fullmatch(rb"0x(?:[0-9a-f]{2})+\n", data):
            raise ValueError(f"Malformed {name}")
        yield bytes.fromhex(data[2:].decode("ascii"))


def literal(name, kind, data):
    # Reify a closed list of numerals once. The string contains only decimal
    # digits and spaces, so arbitrary source bytes never become Lean syntax.
    if not data:
        return f"def {name} : {kind} := []\n"
    values = " ".join(map(str, data))
    convert = "String.toNat!" if kind == "List Nat" else "fun s => s.toNat!.toUInt8"
    return (f"def {name} : {kind} := by_elab\n"
            f'  return Lean.toExpr (("{values}".splitOn " ").map {convert})\n')


def source_literals(files):
    return "".join(literal(k, "List Nat", files[src])
                   for k, src in zip(("shares", "base", "actions"), SOURCES, strict=True))


def literals(files):
    return source_literals(files) + "".join(
        literal(k, "EVM.Bytes", bs) for k, bs in zip(("boot", "body"), images(files), strict=True))


def request(files):
    expected = f"""import FormalEVM.Market.Delivery
import FormalEVM.DSL.Service.Json
namespace FormalEVM.Request
set_option maxRecDepth 160000
set_option maxHeartbeats 80000000
{literals(files)}
def Required : Prop := Market.Delivery shares base actions boot body

#eval IO.println ("ABI " ++ DSL.Exchange.Full.program.abiJson.compress)
end FormalEVM.Request
"""
    binding = """import Expected
namespace FormalEVM.Request
set_option maxRecDepth 160000
set_option maxHeartbeats 80000000
theorem delivered : Required := Market.delivery
#print axioms delivered
end FormalEVM.Request
"""
    return expected, binding


def certify(files):
    # No module, compiler, Lake project or search path from the shipment is loaded.
    package = {"Certificate.lean": "import Expected\n"}
    if "abi.json" in files:
        package["abi.json"] = files["abi.json"].decode("utf-8")
    with TemporaryDirectory(dir=ROOT / ".work") as tmp:
        abi = verify.replay(package, Path(tmp), *request(files))
    return abi.encode("utf-8")


def load(source, package):
    if set(p.name for p in package.iterdir()) != FILES:
        raise ValueError("Unexpected package contents")
    files = read(package, FILES)
    if any(files[name] != data for name, data in read(source, SOURCES).items()):
        raise ValueError("Requested source differs from shipment")
    return files


def emit(source):
    files = read(source, SOURCES)
    for name in IMAGES:
        files[name] = b"0x" + bounded(ROOT / "backend" / f"market.{name}", 100000)
    return files


def write(files, output):
    output.mkdir(parents=True)
    for key, data in files.items():
        (output / key).write_bytes(data)


def export(source, output):
    files = emit(source)
    files["abi.json"] = certify(files)
    write(files, output)
    return files


def run(source, folder, *, create=False):
    if folder.is_symlink() or (create and folder.exists()):
        raise ValueError(f"Expected {'a new' if create else 'a regular'} package directory")
    verify.WORK.mkdir(exist_ok=True)
    lake_build.build("FormalEVM.Market.Delivery", "FormalEVM.DSL.Service.Json")
    if create:
        files = export(source, folder)
    else:
        files = load(source, folder)
        certify(files)
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="independent source directory")
    parser.add_argument("package", type=Path)
    parser.add_argument("--export", action="store_true", help="create a fresh checked package")
    args = parser.parse_args()
    files = run(args.source, args.package, create=args.export)
    abi = json.loads(files["abi.json"])
    methods = sum(row["type"] == "function" for row in abi)
    print(f"Replayed Market.Delivery for {methods} selectors and "
          f"{sum(row['type'] == 'receive' for row in abi)} receive entry")
    checks = {k: hashlib.sha256(v).hexdigest() for k, v in files.items()}
    print("Replayed Market. SHA256 " + json.dumps(checks, sort_keys=True))
    for name, image in zip(IMAGES, images(files)):
        print(name, len(image), hashlib.sha256(image).hexdigest())


if __name__ == "__main__":
    main()


"""Recompile an Exchange extension and check deployment, ABI entry, local methods, quote execution, direct reserve calls, price limits and LP slices."""
import argparse
import hashlib
import json
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

import auto_trust
import lake_build
import market_replay as replay
import verify
import verify_market as package

ENTRY = "FormalEVM.Market.Replay"
ABI = "FormalEVM.DSL.Service.Json"


def request(files, base, total):
    # Only bounded lists of bytes and two checked prices enter Expected.
    expected = f"""import {ENTRY}
import {ABI}
namespace FormalEVM.Request
set_option maxRecDepth 160000
set_option maxHeartbeats 80000000
{package.literals(files)}
def Required : Prop :=
  Market.Replay.Required shares base actions boot body {base} {total}

#eval show IO Unit from do
  match DSL.Service.parse actions DSL.Exchange.Full.imports with
  | .ok p => IO.println ("ABI " ++ p.abiJson.compress)
  | .error _ => throw (IO.userError "Invalid service")
end FormalEVM.Request
"""
    binding = """import Expected
import Certificate
namespace FormalEVM.Request
set_option maxRecDepth 160000
set_option maxHeartbeats 80000000
theorem delivered : Required :=
  ⟨rfl, rfl, DSL.LP.translated, DSL.Exchange.translated,
    Candidate.witness, Candidate.stages⟩
end FormalEVM.Request
"""
    return expected, binding


def regenerate(files, *, export):
    source = files["ExchangeActions.fem"].decode("utf-8")
    plan, = replay.market.trade_plans([source])
    code, labels, _ = replay.market.link_runtime(plan)
    init = replay.market.lp.creation({"slots": [], "initial": []}, {}, code)
    if export:
        for name, image in zip(package.IMAGES, (init, code)):
            files[name] = ("0x" + image.hex() + "\n").encode("ascii")
    # Prevent changes in byte ranges outside the partial proof.
    if tuple(package.images(files)) != (init, code):
        raise ValueError("Market images differ from recompilation")
    return replay.certificate(source, plan, code, labels, init=init, standalone=False)


def certify(files, *, export=False):
    proof = regenerate(files, export=export)
    inputs = {"Certificate.lean": proof}
    if not export:
        inputs["abi.json"] = files["abi.json"].decode("utf-8")
    init, code = package.images(files)
    base, total = replay.pricing(init, code)
    expected, binding = request(files, base, total)
    binding, audit = auto_trust.instrument(binding, "native", ("Candidate",))
    with TemporaryDirectory(dir=verify.WORK) as tmp:
        abi = verify.replay(inputs, Path(tmp), expected, binding, trust_audit=audit)
    if export:
        files["abi.json"] = abi.encode("utf-8")
    return dict(scope="entry-local-quote-direct-payout-factory-routed-limits-and-lp-slices", trust=audit.report, intrinsic=base, deployment=total,
                proofSHA256=hashlib.sha256(proof.encode()).hexdigest(),
                sha256={key: hashlib.sha256(data).hexdigest() for key, data in files.items()})


def run(source, folder, *, export=False):
    files = package.read(source, package.SOURCES) if export else package.load(source, folder)
    if export and (folder.exists() or folder.is_symlink()):
        raise FileExistsError(folder)
    verify.WORK.mkdir(exist_ok=True)
    lake_build.build(ENTRY, ABI,
                     stdout=subprocess.DEVNULL)
    report = certify(files, export=export)
    if export:
        folder.mkdir(parents=True)
        for name, data in files.items():
            (folder / name).write_bytes(data)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="directory with the three independent .fem sources")
    parser.add_argument("package", type=Path, help="six data files, no executable proof code")
    parser.add_argument("--export", action="store_true", help="produce a fresh checked package")
    args = parser.parse_args()
    report = run(args.source, args.package, export=args.export)
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()

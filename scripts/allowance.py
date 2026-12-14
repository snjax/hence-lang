"""Build and replay a Flash borrower constructor and a list of funded calls."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import verify

MAX = (1 << 256) - 1
SUPPLY = 10 ** 24
ROOT = "FormalEVM.Flash.Allowance.delivered"
LOADER = bytes([
    52, 96, 50, 87, 99, 9, 94, 167, 179, 95, 82, 97, 1, 0, 96, 32, 82, 96, 32, 96, 176, 96, 64, 57,
    95, 95, 96, 68, 96, 28, 95, 96, 30, 97, 117, 48, 241, 21, 96, 50, 87, 96, 122, 128, 96, 54, 95,
    57, 95, 243, 91, 95, 95, 253,
])


def image(name, kind="runtime"):
    text = (verify.ROOT / "backend" / f"{name}.{kind}.hex").read_text()
    return bytes.fromhex(text.strip().removeprefix("0x"))


def validate(n, x, y, amounts):
    if type(amounts) is not list or any(type(a) is not int or not 0 <= a <= MAX for a in [n, x, y, *amounts]):
        raise ValueError("Expected uint256 numbers")
    if x + y > SUPPLY:
        raise ValueError("Funding exceeds the issued supply")


def inputs(path):
    params = json.loads(path.read_text(), object_pairs_hook=verify.unique)
    keys = ("allowance", "pool", "borrower", "amounts")
    if type(params) is not dict or set(params) != set(keys):
        raise ValueError("Expected exactly allowance, pool, borrower and amounts")
    args = tuple(params[k] for k in keys)
    validate(*args)
    return args


def forecast(n, x, y, amounts):
    fees = 0
    rows = []
    for amount in amounts:
        fee = 1 + amount // 1000
        ok = 0 < amount <= x and fee <= y and amount + fee <= n and fees + fee <= MAX
        if ok:
            x, y, fees = x + fee, y - fee, fees + fee
            if n != MAX:
                n -= amount + fee
        rows.append(dict(success=ok, pool=x, borrower=y, allowance=n, fees=fees))
    return rows


def certificate(n, x, y, amounts, init, runtime, gas, receipts):
    records = ",\n      ".join(
        f'({str(row["success"]).lower()}, ⟨{row["pool"]}, {row["borrower"]}, '
        f'{row["allowance"]}, {row["fees"]}⟩)' for row in receipts)
    return f"""import FormalEVM.Flash.Allowance.Anvil

namespace FormalEVM.Flash.Allowance
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

theorem delivered :
    Client.code = {list(runtime)} ∧
    Checked {n} {x} {y} {amounts} {list(init)} {gas}
      [{records}] := by
  refine ⟨by decide +kernel, certify ?_ ?_ ?_ ?_ ?_ ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [price]
    decide +kernel
  · decide +kernel

#print axioms {ROOT}
end FormalEVM.Flash.Allowance
"""


def package(n, x, y, amounts):
    validate(n, x, y, amounts)
    runtime = image("flash_client")
    arg = n.to_bytes(32)
    init = LOADER + runtime + arg
    gas = 87287 if n == 0 else 107187 + 12 * (len(arg) - arg.count(0))
    receipts = forecast(n, x, y, amounts)
    scenario = dict(allowance=n, pool=x, borrower=y, amounts=amounts, gas=gas, receipts=receipts)
    return {"creation.hex": init.hex() + "\n", "runtime.hex": runtime.hex() + "\n",
            "scenario.json": json.dumps(scenario, sort_keys=True, indent=2) + "\n",
            "Certificate.lean": certificate(n, x, y, amounts, init, runtime, gas, receipts)}


def replay(source):
    verify.WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=verify.WORK) as tmp:
        folder = Path(tmp)
        path = folder / "Certificate.lean"
        path.write_text(source)
        env = verify.environment(folder)
        proc = subprocess.run(["lean", "--trust=0", f"--root={folder}", "-o",
                               path.with_suffix(".olean"), path],
                              env=env, cwd=verify.ROOT, capture_output=True, text=True)
        if proc.returncode:
            raise ValueError(proc.stdout + proc.stderr)
        seen = re.findall(r"^'(\S+)' depends on axioms: \[([^\]]*)\]$", proc.stdout, re.M)
        if len(seen) != 1 or seen[0][0] != ROOT or set(seen[0][1].split(", ")) - verify.ALLOWED:
            raise SystemExit("Unexpected axioms or theorem name\n" + proc.stdout)
        result = subprocess.run(["leanchecker", "-v", "Certificate"], cwd=verify.ROOT,
                                env=env, capture_output=True, text=True)
        if result.returncode or re.findall(r"^replaying (\S+)$", result.stdout, re.M) != ["Certificate"]:
            raise SystemExit("Replay failed\n" + result.stdout + result.stderr)


def checked(n, x, y, amounts):
    files = package(n, x, y, amounts)
    replay(files["Certificate.lean"])
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scenario", type=Path)
    target = parser.add_mutually_exclusive_group()
    target.add_argument("--out", type=Path)
    target.add_argument("--check", type=Path)
    args = parser.parse_args()
    files = checked(*inputs(args.scenario))
    if args.out:
        args.out.mkdir(parents=True)
        for name, text in files.items():
            (args.out / name).write_text(text)
    if args.check:
        if args.check.is_symlink() or set(files) != {p.name for p in args.check.iterdir()}:
            raise SystemExit("Unexpected Flash package contents")
        for name, text in files.items():
            path = args.check / name
            if path.is_symlink() or not path.is_file() or path.read_bytes() != text.encode():
                raise SystemExit("Unexpected Flash file: " + name)
    digest = {k: hashlib.sha256(v.encode()).hexdigest() for k, v in files.items()}
    print("Replayed FlashAllowance. SHA256 " + json.dumps(digest, sort_keys=True))
    print(files["scenario.json"], end="")


if __name__ == "__main__":
    main()

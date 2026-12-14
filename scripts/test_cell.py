"""Negative controls for independent verification of a stateful formula."""
import argparse
import json
from pathlib import Path
import re
import subprocess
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
            meter[key] = "standard" if meter[key] != "standard" else "unknown"
        else:
            meter[key] ^= 1
        yield key, source, {**package, "meter.json": json.dumps(meter)}

    abi = json.loads(package["abi.json"])
    abi[0]["stateMutability"] = "payable"
    yield "abi.json", source, {**package, "abi.json": json.dumps(abi)}

    # Equal-length tails differ only in whether ABI overflow precedes SSTORE.
    early, late = bytes.fromhex("601a57805f55"), bytes.fromhex("815f55601a57")
    rt = bytes.fromhex(package["runtime.hex"])
    for before, after in ((early, late), (late, early)):
        if rt.endswith(before + bytes.fromhex("5f5260205ff3")):
            other = rt[:-12] + after + rt[-6:]
            yield "exit order", source, {**package, "runtime.hex": other.hex()}
            break

    changed, count = re.subn(r"^(\s*let\s+\w+\s*=\s*)([^\n]+)$", r"\1(\2) + 1", source,
                             count=1, flags=re.M)
    if count != 1:
        raise AssertionError("Expected a one-line let binding in this example")
    yield "formula", changed, package


def reject(source, package, folder):
    """Reuse the verified certificate and check all altered obligations in one Lean invocation."""
    abi = json.loads(package["abi.json"])
    cases, claims = {}, set()
    imports, lines = {"import Certificate"}, []
    for idx, (key, changed, modified) in enumerate(controls(source, package)):
        try:
            verify.compare_abi(modified, abi)
            code = [bytes.fromhex(modified[k + ".hex"].strip().removeprefix("0x"))
                    for k in ("creation", "runtime", "inline")]
            expected, binding = verify_cell.obligation(changed, *code, json.loads(modified["meter.json"]))
        except SystemExit as error:
            if (key == "layout" and "Unknown cell layout" in str(error) or
                    key == "abi.json" and "ABI differs" in str(error)):
                print(f"Rejected altered {key}")
                continue
            raise

        # Use precisely the constructor checked by verify_cell, in fresh namespaces.
        # Reject unrelated diagnostics, including timeouts and ill-formed controls.
        claims.add(key)
        namespace = f"FormalEVM.Rejection{idx}"
        for line in expected.splitlines():
            if line.startswith("import "):
                imports.add(line)
            elif not line.startswith("#eval "):
                lines.append(line.replace("FormalEVM.Request", namespace))
        lines.append("section")
        for line in binding.splitlines():
            if line.startswith(("import ", "#print ")):
                continue
            lines.append(line.replace("FormalEVM.Request", namespace))
            if line.startswith("  "):
                cases[len(lines)] = key
        lines.append("end")

    file = folder / "Controls.lean"
    file.write_text("\n".join(sorted(imports) + lines) + "\n")
    proc = subprocess.run(["lean", "--json", "--trust=0", f"--root={folder}", file], cwd=verify.ROOT,
                          env=verify.environment(folder), text=True, capture_output=True)
    rejected = set()
    for line in proc.stdout.splitlines():
        message = json.loads(line)
        if message["severity"] != "error":
            continue
        key = cases.get(message["pos"]["line"] - len(imports))
        if key is None or not any(msg in message["data"].lower() for msg in
                                  ("mismatch", "decide' proved", "is false")):
            raise AssertionError(f"Unexpected diagnostic {message}")
        rejected.add(key)
    if proc.returncode != 1 or proc.stderr:
        raise AssertionError(f"Unexpected compiler result {proc.returncode} {proc.stderr}")
    accepted = claims - rejected
    if accepted:
        raise AssertionError(f"Accepted altered {sorted(accepted)}")
    for key in sorted(rejected):
        print(f"Rejected altered {key}")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("source", type=Path)
    cli.add_argument("package", type=Path)
    args = cli.parse_args()
    verify.WORK.mkdir(exist_ok=True)
    source, package = args.source.read_text(), verify.read(args.package)
    with TemporaryDirectory(dir=verify.WORK) as tmp:
        verify_cell.check(source, package, Path(tmp))
        reject(source, package, Path(tmp))


if __name__ == "__main__":
    main()

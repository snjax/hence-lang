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
    keyed = json.loads(package["meter.json"])["layout"].startswith("account-")
    for key in ("runtime.hex", "creation.hex", "inline.hex"):
        data = bytearray.fromhex(package[key])
        data[-1] ^= 1
        yield key, source, {**package, key: data.hex()}

    for key in json.loads(package["meter.json"]):
        meter = json.loads(package["meter.json"])
        if key == "layout":
            meter[key] = "standard" if not keyed and meter[key] != "standard" else "unknown"
        else:
            meter[key] ^= 1
        yield key, source, {**package, "meter.json": json.dumps(meter)}

    abi = json.loads(package["abi.json"])
    abi[0]["stateMutability"] = "payable"
    yield "abi.json", source, {**package, "abi.json": json.dumps(abi)}

    # Equal-length tails differ only in whether ABI overflow precedes SSTORE.
    early, late = bytes.fromhex("601a57805f55"), bytes.fromhex("815f55601a57")
    rt = bytes.fromhex(package["runtime.hex"])
    if keyed:
        early, late = bytes.fromhex("603157803355"), bytes.fromhex("813355603157")
        # Corrupt the key for one access at a time. Keep creation and runtime
        # consistent so the mismatch is observable independently of linking.
        init = bytes.fromhex(package["creation.hex"])
        assert init.endswith(rt)
        load = 57
        layout = json.loads(package["meter.json"])["layout"]
        if layout in ("account-early", "account-fused"):
            fused = layout == "account-fused"
            meter = json.loads(package["meter.json"])
            meter["layout"] = "account-early" if fused else "account-fused"
            yield "gate price", source, {**package, "meter.json": json.dumps(meter)}
            load, guard = (60, 54) if fused else (64, 57)
            assert rt[guard:guard + 4] == bytes.fromhex("81151760" if fused else "80603f57")
            changed = rt[:guard] + b"\x15" + rt[guard + 1:]
            yield "input domain", source, {**package, "runtime.hex": changed.hex(),
                                          "creation.hex": (init[:-len(rt)] + changed).hex()}
        for what, pos in (("read key", load), ("write key", rt.rindex(b"\x55") - 1)):
            assert rt[pos] == 0x33
            changed = rt[:pos] + b"\x5f" + rt[pos + 1:]
            yield what, source, {**package, "runtime.hex": changed.hex(),
                                 "creation.hex": (init[:-len(rt)] + changed).hex()}
    for before, after in ((early, late), (late, early)):
        if rt.endswith(before + bytes.fromhex("5f5260205ff3")):
            other = rt[:-12] + after + rt[-6:]
            yield "exit order", source, {**package, "runtime.hex": other.hex()}
            break

    changed, count = re.subn(r"^(\s*let\s+\w+\s*=(?!\s*Account\()\s*)([^\n]+)$", r"\1(\2) + 1", source,
                             count=1, flags=re.M)
    if count != 1:
        raise AssertionError("Expected a one-line let binding in this example")
    yield "formula", changed, package
    yield "spelling", source + "\n", package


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
    source, package = args.source.read_bytes().decode("utf-8"), verify.read(args.package)
    with TemporaryDirectory(dir=verify.WORK) as tmp:
        verify_cell.check(source, package, Path(tmp))
        reject(source, package, Path(tmp))


if __name__ == "__main__":
    main()

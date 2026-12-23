"""Run the Core milestones and their negative controls.

Without options every milestone must be ready and pass. Only this mode counts
for a release. --ready runs the finished milestones during development and
--check validates the manifest without starting the engine.

The suite starts one program, scripts/core.py, with these commands.

  build SOURCE PACKAGE     create a new package and verify it
  verify SOURCE PACKAGE    rebuild the claim from SOURCE and the package bytes

Both accept --block-gas-limit N. Exit code 0 means verified and 3 means
rejected. Any other code is an error and never counts as a passed control.
The last line of stdout is a JSON object. A verified package reports

  {"schema": "hence.core.report.v1", "status": "verified", "theorem": NAME,
   "sourceSha256": H, "creationSha256": H, "runtimeSha256": H,
   "blockGasLimit": N, "constructor": ENTRY, "methods": [ENTRY, ...],
   "storage": {"queries": Q, "bound": B}, "premises": [],
   "axioms": [...], "native": [...], "solvers": [...]}

where ENTRY is {"signature": S, "gas": N, "reverts": [{"kind": K,
"condition": TEXT, "line": N or null}, ...]}. A rejection reports

  {"schema": "hence.core.rejection.v1", "status": "rejected", "reason": R,
   "open": [{"method", "line", "path", "goal", "assumptions"}, ...]}

KINDS and REASONS below list the values of K and R. This program is not
trusted. A mistake here can hide a missing test but cannot create a proof.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "tests/core/milestones.json"
DRIVER = (sys.executable, "-B", str(ROOT / "scripts/core.py"))
FILES = {"source.hence", "creation.hex", "runtime.hex", "abi.json", "hints.json"}
KINDS = {"require", "debit", "undefined", "no-solution", "result-width", "abi",
         "static-write", "reentry", "external-call", "gas"}
# Every entry can reject a malformed request or run out of gas.
COMMON = {"abi", "gas"}
REASONS = {"source", "bytes", "layout", "hints", "gas", "condition", "unrepresentable", "unsupported"}
# The checker must reach the altered part. A parser error proves nothing about it.
FOUND = REASONS - {"source", "unsupported"}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
OPCODES = {"ADD": 0x01, "SUB": 0x03, "LT": 0x10, "GT": 0x11, "OR": 0x17, "XOR": 0x18,
           "POP": 0x50, "SSTORE": 0x55}
TIMEOUT = 3 * 3600


class Failure(Exception):
    pass


def need(condition, message):
    if not condition:
        raise Failure(message)


def load(path=MANIFEST):
    """Read the manifest and check that every control changes its source."""
    data = json.loads(path.read_text())
    need(type(data["blockGasLimit"]) is int and data["blockGasLimit"] > 0, "invalid block gas limit")
    ids = [row["id"] for row in data["milestones"]]
    need(len(set(ids)) == len(ids), "duplicate milestone")
    for row in data["milestones"]:
        need(type(row["ready"]) is bool, f"{row['id']}: ready must be true or false")
        need(row["cases"] or not row["ready"], f"{row['id']}: a ready milestone needs a case")
        for case in row["cases"]:
            source = (ROOT / case["source"]).read_text()
            need(set(case["methods"]) >= {"constructor"}, f"{case['source']}: list the constructor")
            for name, kinds in case["methods"].items():
                need(set(kinds) <= KINDS - COMMON, f"{case['source']}: unknown revert kind for {name}")
            limits = case.get("gasBelow", {})
            need(limits.keys() - {"comment"} <= case["methods"].keys(), f"{case['source']}: gas target for an unknown method")
            need(any(e["expect"] == "stale" for e in case["edits"]), f"{case['source']}: no stale control")
            for item in case["edits"]:
                need(item["expect"] in ("stale", "refused"), f"{item['name']}: unknown expectation")
                edited(source, item)
            for before, after in case["opcodes"]:
                need({before, after} <= OPCODES.keys() and before != after, f"unknown opcode in {case['source']}")
    return data


def edited(source, item):
    before, after = item["replace"]
    need(source.count(before) == item.get("count", 1) and before != after,
         f"review the control '{item['name']}' after a change to its source")
    return source.replace(before, after)


def invoke(driver, *args):
    command = [*driver, *map(str, args)]
    print("+", *command, flush=True)
    try:
        proc = subprocess.run(command, cwd=ROOT, stdout=subprocess.PIPE, text=True, timeout=TIMEOUT)
    except subprocess.TimeoutExpired as exc:
        raise Failure(f"{args[0]} exceeded {TIMEOUT} seconds") from exc
    print(proc.stdout, end="", flush=True)
    status = {0: "verified", 3: "rejected"}.get(proc.returncode)
    need(status, f"{args[0]} ended with an error, exit code {proc.returncode}")
    try:
        data = json.loads(proc.stdout.splitlines()[-1])
        valid = data["status"] == status and (status == "verified" or data["reason"] in REASONS)
    except (IndexError, KeyError, TypeError, ValueError) as exc:
        raise Failure(f"{args[0]} printed no valid result") from exc
    need(valid, f"{args[0]} printed a result that contradicts its exit code")
    return data


def accept(driver, *args):
    data = invoke(driver, *args)
    need(data["status"] == "verified", f"{args[0]} rejected a valid input: {data.get('reason')}")
    return data


def reject(driver, name, *args, reasons=FOUND):
    data = invoke(driver, *args)
    need(data["status"] == "rejected", f"negative control '{name}' was accepted")
    need(data["reason"] in reasons, f"'{name}' was rejected for {data['reason']} before its fault was checked")
    print(f"Rejected '{name}' ({data['reason']})", flush=True)
    return data


def read_hex(path):
    return bytes.fromhex(path.read_text().strip().removeprefix("0x"))


def write_hex(path, data):
    path.write_text("0x" + data.hex() + "\n")


def swap(code, before, after):
    """Replace one opcode everywhere, leaving PUSH arguments alone."""
    out, pc = bytearray(code), 0
    while pc < len(code):
        if code[pc] == OPCODES[before]:
            out[pc] = OPCODES[after]
        pc += code[pc] - 0x5e if 0x60 <= code[pc] <= 0x7f else 1
    return bytes(out)


def check_report(report, package, case, limit):
    names = {p.name for p in package.iterdir()}
    need(FILES <= names, f"package lacks {', '.join(sorted(FILES - names))}")
    need((package / "source.hence").read_bytes() == (ROOT / case["source"]).read_bytes(),
         "package contains a different source")
    actual = dict(source=(package / "source.hence").read_bytes(),
                  creation=read_hex(package / "creation.hex"), runtime=read_hex(package / "runtime.hex"))
    for name, data in actual.items():
        need(report[name + "Sha256"] == sha256(data).hexdigest(), f"report names a different {name}")
    need(report["schema"] == "hence.core.report.v1" and report["theorem"], "report names no theorem")
    need(report["premises"] == [], f"theorem has open premises: {report['premises']}")
    need(set(report["axioms"]) <= AXIOMS, f"unexpected axioms: {report['axioms']}")
    need(isinstance(report["native"], list) and isinstance(report["solvers"], list), "incomplete trust report")
    need(report["storage"]["queries"] and report["storage"]["bound"], "report states no storage bound")
    need(report["blockGasLimit"] == limit, "report uses a different block gas limit")
    rows = [dict(report["constructor"], signature="constructor"), *report["methods"]]
    found = {row["signature"]: row for row in rows}
    need(len(found) == len(rows) and found.keys() == case["methods"].keys(), "report lists different methods")
    for name, row in found.items():
        need(type(row["gas"]) is int and 0 < row["gas"] <= limit, f"{name} has no gas bound within the block limit")
        kinds = {r["kind"] for r in row["reverts"]}
        need(all(r["condition"] for r in row["reverts"]), f"{name} has a revert without a condition")
        target = case.get("gasBelow", {}).get(name, limit + 1)
        need(row["gas"] < target, f"{name} needs {row['gas']} gas, the target is below {target}")
        # An extra kind is an undeclared revert. A missing kind is an incomplete explanation.
        need(kinds - COMMON == set(case["methods"][name]),
             f"{name} reverts for {sorted(kinds - COMMON)}, expected {sorted(case['methods'][name])}")


def run_case(case, limit, driver=DRIVER):
    source = ROOT / case["source"]
    option = ("--block-gas-limit", limit)
    with TemporaryDirectory(dir=ROOT / ".work", prefix="core-") as tmp:
        root = Path(tmp)
        built = root / "built"
        report = accept(driver, "build", source, built, *option)
        # Verification must not depend on the directory that produced the package.
        package = root / "moved/package"
        package.parent.mkdir()
        built.rename(package)
        need(accept(driver, "verify", source, package, *option) == report,
             "build and verify reports differ")
        check_report(report, package, case, limit)

        def altered(name):
            folder = root / name
            shutil.copytree(package, folder)
            return folder

        for i, item in enumerate(case["edits"]):
            changed = root / f"edit{i}.hence"
            changed.write_text(edited(source.read_text(), item))
            if item["expect"] == "stale":
                # Replace the enclosed copy too, so only the bytes disagree with the source.
                folder = altered(f"stale{i}")
                (folder / "source.hence").write_bytes(changed.read_bytes())
                reject(driver, item["name"], "verify", changed, folder, *option)
            else:
                reject(driver, item["name"], "build", changed, root / f"refused{i}", *option,
                       reasons=REASONS - {"unsupported"})
                need(not (root / f"refused{i}").exists(), f"'{item['name']}' left a package behind")
        creation, runtime = (read_hex(package / f"{k}.hex") for k in ("creation", "runtime"))
        need(creation.count(runtime) == 1, "creation code does not contain the runtime exactly once")
        for before, after in case["opcodes"]:
            image = swap(runtime, before, after)
            need(image != runtime, f"runtime contains no {before}")
            folder = altered(f"{before}-{after}")
            write_hex(folder / "runtime.hex", image)
            write_hex(folder / "creation.hex", creation.replace(runtime, image))
            reject(driver, f"{before} replaced by {after}", "verify", source, folder, *option)
        folder = altered("runtime-only")
        write_hex(folder / "runtime.hex", runtime + b"\x00")
        reject(driver, "runtime differs from the installed code", "verify", source, folder, *option)
        folder = altered("no-hints")
        (folder / "hints.json").write_text("{}\n")
        reject(driver, "missing hints", "verify", source, folder, *option)
        # A limit below the cost of any transaction must fail on gas alone.
        reject(driver, "block gas limit of 1", "verify", source, package, "--block-gas-limit", 1, reasons={"gas"})


def run(data, *, ready_only=False, driver=DRIVER):
    pending = [row["id"] for row in data["milestones"] if not row["ready"]]
    if pending:
        print("Pending milestones  " + ", ".join(pending), flush=True)
        need(ready_only, "the Core gate stays closed while a milestone is pending")
    (ROOT / ".work").mkdir(exist_ok=True)
    for row in data["milestones"]:
        for case in row["cases"] if row["ready"] else ():
            print(f"Milestone {row['id']}  {case['source']}", flush=True)
            run_case(case, data["blockGasLimit"], driver)
            print(f"Passed {row['id']}  {case['source']}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--ready", action="store_true", help="run ready milestones only, not a release check")
    mode.add_argument("--check", action="store_true", help="validate the manifest without running the engine")
    args = parser.parse_args()
    try:
        data = load()
        if not args.check:
            run(data, ready_only=args.ready)
    except (Failure, OSError, KeyError, TypeError, ValueError) as exc:
        raise SystemExit(f"core suite: {type(exc).__name__}: {exc}") from exc


if __name__ == "__main__":
    main()

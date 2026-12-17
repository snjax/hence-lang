"""Exercise request-only Fixed projects without giving the compiler any Anvil receipts."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import fixed_project as project
from fixed_project_replay import gas_column

ROOT = project.views.fixed.ROOT
EXAMPLES = ROOT / "examples/fixed"


def inputs(folder, name):
    """Only constructor arguments and top-level call envelopes enter the build directory."""
    source = folder / (name + ".json")
    journal = folder / (name + "Requests.json")
    manifest = json.loads((EXAMPLES / source.name).read_bytes())
    spec = {k: str(EXAMPLES / manifest[k]) for k in ("providers", "client", "rules")}
    spec["history"] = dict(file=journal.name, clientRole=name.lower(), inputs=True)
    if name == "Market":
        # Exercise both the concrete-key check and an additional, explicit scope.
        spec["checks"] = {"scoped": dict(peerScope=str(EXAMPLES / manifest["peerScope"]))}
    source.write_text(json.dumps(spec, indent=2))
    bench = ROOT / ("bench/results/project_" + name.lower())
    oracle = list(map(json.loads, (bench / "history.jsonl").read_bytes().splitlines()))
    rows = []
    for r in oracle:
        entry = {k: r[k] for k in ("from", "to", "input", "gasLimit")}
        entry["timestamp"] = r.get("timestamp", 0)
        if r["type"] == "CREATE":
            entry["role"] = r["role"]
        rows.append(entry)
    journal.write_text(json.dumps(rows, indent=2))
    return source, journal, oracle


def fast(source, journal, oracle):
    plan = project.read(source)
    replay = plan.history
    assert replay.replays == (replay,) and not plan.guided
    assert len(replay.steps) == len(oracle)
    assert replay.report()["receipts"] == "computed" and "execution" not in replay.report()
    definition, claim, _, _ = replay.render(0, plan.rules.tokens, plan.indices, "Example", "native_decide")
    assert "ProjectReplay.execute" in definition and ".returned" not in definition
    assert all(check in claim for check in ("Result.isSome", "ProjectReplay.binds", "firstDivergence"))
    manifest = json.loads(source.read_bytes())
    for change in (dict(inputs=1), dict(replay=[]), dict(optimize=True), dict(clientRole=plan.rules.tokens[0])):
        source.write_text(json.dumps(manifest | {"history": manifest["history"] | change}))
        try:
            project.read(source)
        except ValueError:
            continue
        raise AssertionError(change)
    source.write_text(json.dumps(manifest))
    raw = journal.read_bytes()
    rows = json.loads(raw)
    i = next(i for i, t in enumerate(rows) if "role" not in t)

    def reject(data):
        journal.write_bytes(data)
        try:
            project.read(source)
        except ValueError:
            return
        raise AssertionError(data[:400])

    for idx, change in ((0, dict(output="runtime")), (1, dict(to=rows[0]["to"])),
                        (i, dict(gasUsed=0)), (i, dict(output="0x")), (i, dict(children=[])),
                        (i, {"from": rows[0]["to"]}), (i, dict(timestamp=True)), (i, dict(gasLimit=-1)),
                        (i, dict(role="unused")), (i, dict(input="0x0"))):
        altered = rows.copy()
        altered[idx] = rows[idx] | change
        reject(json.dumps(altered).encode())
    reject(json.dumps([rows[i], *rows]).encode())
    reject(raw.replace(b'"input":', b'"input":"0x", "input":', 1))
    journal.write_bytes(raw)


def command(action, source, out, failure=None):
    proc = subprocess.run([sys.executable, "-B", "scripts/fem.py", action, source, out,
                           "--trust", "native", "--engine", "project"], cwd=ROOT, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if failure:
        assert proc.returncode and failure in proc.stdout and not out.exists(), proc.stdout[-2000:]
    else:
        assert not proc.returncode and "computed and checked" in proc.stdout, proc.stdout[-2000:]


def compare(out, journal, oracle, name):
    # The independent Anvil receipt and gas files are an oracle for the test only.
    gas = ROOT / ("bench/results/project_" + name.lower()) / "gas.tsv"
    used = gas_column(gas.read_bytes(), name, len(oracle))
    info = json.loads((out / "project.json").read_bytes())["history"]
    assert info["sha256"] == sha256(journal.read_bytes()).hexdigest()
    assert info["nested"] == sum(len(t["children"]) for t in oracle) > 0
    assert info["gasUsed"] == sum(used)
    assert any(t["error"] for t in oracle)
    for r, a, n in zip(oracle, info["execution"], used, strict=True):
        status = "created" if r["type"] == "CREATE" else "returned" if r["ok"] else "reverted"
        assert a == dict(status=status, output=r["output"], logs=len(r["logs"]),
                         children=len(r["children"]), keep=True, gasUsed=n), (r["index"], a, n)
    checks = sorted((out / "checks").glob("*.lean"))
    assert [c.stem for c in checks] == (["scoped"] if name == "Market" else [])
    for cert in [out / "Linked.lean", *checks]:
        audit = json.loads(cert.with_suffix(".lean.trust.json").read_bytes())
        assert audit["theorem"] == "FormalEVM.Request.delivered"
        assert audit["sourceProofSHA256"] == sha256(cert.read_bytes()).hexdigest()
        assert {entry["provider"] for entry in audit["additional"]} == {"native_decide"}
        text = cert.read_text()
        assert all(token in text for token in ("ProjectNetwork.Replayed", "trace0Result.isSome = true",
                                                "ProjectReplay.execute", "ProjectReplay.firstDivergence"))
    print(f"{name}: {len(oracle)} transactions, {info['nested']} children, {sum(used)} gas")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", type=Path, help="create request-only examples in a new directory")
    mode.add_argument("--linked", action="store_true", help="build and verify both projects in Lean")
    args = parser.parse_args()
    if args.write:
        args.write.mkdir(parents=True)
        for name in ("Pool", "Market"):
            inputs(args.write, name)
        return
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        for name in ("Pool", "Market"):
            source, journal, oracle = inputs(folder, name)
            fast(source, journal, oracle)
            if args.linked:
                out = folder / name
                command("build", source, out)
                compare(out, journal, oracle, name)
                command("verify", source, out)
        if args.linked:
            # Same Token image, two different roles. Swapping labels preserves all bytes
            # but violates the link to the client constructor.
            records = json.loads(journal.read_bytes())
            records[0]["role"], records[1]["role"] = records[1]["role"], records[0]["role"]
            journal.write_text(json.dumps(records))
            command("build", source, folder / "swapped", failure="ProjectReplay.binds")
    print("Request-only project checks passed.")


if __name__ == "__main__":
    main()

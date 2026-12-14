"""Собрать, измерить и сохранить данные воспроизводимого эксперимента ERC-20."""
import argparse
import subprocess

from build import (ROOT, SOLC, compile_token, compile_yul, configuration,
                   parameters, render_yul, save_json, sha256)
from chain import anvil, fixtures, measure
from scenario import signature

ORDINARY = ("transfer.new", "transfer.existing", "approve.finite",
            "transferFrom.partial", "transferFrom.infinite")
METHODS = ("transfer.", "approve.", "transferFrom.")


def digest(hexdata):
    return sha256(bytes.fromhex(hexdata[2:]))


def totals(sample):
    good = [step["label"] for step in sample["steps"] if step["success"]]
    gas = sample["gas"]
    return {
        "successful": sum(gas[k] for k in good),
        "successfulWriteMethods": sum(gas[k] for k in good if k.startswith(METHODS)),
        "ordinary": sum(gas[k] for k in ORDINARY),
        "rejected": sum(gas[k] for k in gas if k not in good),
        "deploy": sample["deployment"]["gas"]
    }


def rank(row):
    return row["successful"], row["deploy"]


def probe_gas(client):
    state = client.call("evm_snapshot")
    try:
        a, b = client.call("eth_accounts")[:2]
        results = {}
        for payload in ("0x", "0x00", "0xff"):
            tx = {"from": a, "to": b, "gas": hex(100000), "data": payload}
            receipt = client.send(tx)
            assert receipt["status"] == "0x1"
            results[payload] = int(receipt["gasUsed"], 16)
        return results
    finally:
        assert client.call("evm_revert", state)


def search(client, cfg):
    rows, known = [], {}

    def trial(label, token):
        fingerprint = digest(token["creation"])
        if fingerprint not in known:
            known[fingerprint] = measure(client, token, cfg, check_every_state=False)
        sample = known[fingerprint]
        row = dict(label=label, **totals(sample), bytes=len(token["runtime"]) // 2 - 1,
                   runtimeSha256=digest(token["runtime"]))
        rows.append(row)
        print(f"{label:<28} successful {row['successful']:>8}  ordinary {row['ordinary']:>6}"
              f"  deploy {row['deploy']:>6}  runtime {row['bytes']:>4}", flush=True)
        return row

    references = []
    for via_ir in (False, True):
        for runs in (200, 10000, 1000000):
            token = compile_token("Reference", cfg, runs, via_ir)
            row = trial(f"OZ {'viaIR' if via_ir else 'legacy'} {runs}", token)
            references.append((row, token))
    refrow, ref = min(references, key=lambda pair: rank(pair[0]))
    refrow["selected"] = True
    inline = compile_token("Candidate", cfg)
    assert inline["abi"] == ref["abi"] and inline["selectors"] == ref["selectors"]
    bestrow = trial("Solidity inline assembly", inline)

    hashes = {e["name"]: client.keccak(signature(e).encode())
              for e in ref["abi"] if e["type"] in ("event", "error")}
    for full, selector in ref["selectors"].items():
        assert client.keccak(full.encode())[2:10] == selector

    def candidate(params, options):
        flags = options.copy()
        source = render_yul(params, ref, hashes, flags.pop("reuse", False), flags.pop("direct", False))
        return compile_yul(ref, source, **flags)

    rounds = [
        ("Yul", {}),
        ("reuse scratch memory", {"reuse": True}),
        ("direct branches", {"direct": True}),
        ("optimizer runs 200", {"runs": 200}),
        ("optimizer runs 1000000", {"runs": 1000000}),
        ("disable inliner", {"inliner": False}),
        ("disable CSE", {"cse": False}),
        ("disable Yul optimizer", {"yul": False}),
    ]
    selected, stalled = {}, 0
    for label, patch in rounds:
        opts = {**selected, **patch}
        row = trial(label, candidate(cfg, opts))
        row["options"] = opts
        if rank(row) < rank(bestrow):
            bestrow, selected, stalled = row, opts, 0
        else:
            stalled += 1
        row["stalled"] = stalled
        if stalled == 2:
            break
    assert "options" in bestrow and stalled == 2
    bestrow["selected"] = True
    typed = candidate(cfg, selected)
    empty = candidate({**cfg, "typedBalance": False}, selected)
    return {"reference": ref, "typed": typed, "empty": empty}, rows


def compare(samples):
    reference = samples["reference"]
    for sample in samples.values():
        for key in ("states", "accounts", "contract"):
            assert sample[key] == reference[key]
        assert sample["deployment"]["logs"] == reference["deployment"]["logs"]
    assert samples["typed"]["steps"] == reference["steps"]
    changes = []
    for typed, empty in zip(reference["steps"], samples["empty"]["steps"], strict=True):
        if typed["returndata"].startswith("0xe450d38c"):
            assert not typed["success"] and not typed["logs"] and typed["before"] == typed["after"]
            assert empty == {**typed, "returndata": "0x"}
            changes.append({"label": typed["label"], "typed": typed["returndata"],
                            "empty": empty["returndata"], "success": False,
                            "stateUnchanged": True})
        else:
            assert typed == empty
    return changes


def manifest(client, token):
    out = {k: token[k] for k in ("settings", "sources")}
    for key in ("creation", "runtime"):
        blob = bytes.fromhex(token[key][2:])
        out[key] = {"bytes": len(blob), "sha256": sha256(blob), "keccak256": client.keccak(blob)}
    return out


def traces(samples):
    steps = []
    for t, tx in zip(samples["reference"]["steps"], samples["empty"]["steps"], strict=True):
        steps.append({**t, "returndataEmpty": tx["returndata"],
                      "gas": {name: s["gas"].get(t["label"]) for name, s in samples.items()}})
    return steps


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--balance-error", choices=("typed", "empty"))
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Для проверок отключите оптимизацию Python")
    for line in (ROOT / "vendor.sha256").read_text().splitlines():
        checksum, source = line.split()
        assert sha256((ROOT / source).read_bytes()) == checksum, source
    cfg = configuration()
    if args.balance_error:
        cfg["typedBalance"] = args.balance_error == "typed"
    selected = "typed" if cfg["typedBalance"] else "empty"
    solc = subprocess.check_output([SOLC, "--version"], text=True).splitlines()[-1]
    assert "0.8.34+" in solc
    version = subprocess.check_output(["anvil", "--version"], text=True).splitlines()[:2]
    with anvil() as client:
        fork = client.call("anvil_nodeInfo")["hardFork"]
        assert fork.lower() == "cancun"
        controls = probe_gas(client)
        tokens, rows = search(client, {**cfg, "typedBalance": True})
        samples = {name: measure(client, token, {**cfg, "typedBalance": name != "empty"})
                   for name, token in tokens.items()}
        for row in rows:
            if row.get("selected"):
                role = "typed" if "options" in row else "reference"
                assert row["runtimeSha256"] == digest(tokens[role]["runtime"])
                assert all(row[key] == n for key, n in totals(samples[role]).items())
        changes = compare(samples)
        reference = samples["reference"]
        assert "transfer.insufficient" in {change["label"] for change in changes}
        steps = traces(samples)
        validation = {name: measure(client, token, {**cfg, "typedBalance": name != "empty"},
                                    validation_only=True) for name, token in tokens.items()}
        extra_changes = compare(validation)
        assert [x["label"] for x in extra_changes] == ["transferFrom.emptySource"]
        extra = {"states": validation["reference"]["states"], "steps": traces(validation)}
        report = {
            "config": cfg, "selected": selected,
            "tools": {"solc": solc, "anvil": version, "hardFork": fork},
            "controlGasEOA": controls, "ordinaryLabels": ORDINARY,
            "contracts": {name: manifest(client, token) for name, token in tokens.items()},
            "search": rows,
            "totals": {name: totals(s) for name, s in samples.items()},
            "balanceErrorChanges": changes, "contract": reference["contract"],
            "accounts": reference["accounts"], "constructorLogs": reference["deployment"]["logs"],
            "states": reference["states"], "steps": steps,
            "validationCases": len(extra["steps"])
        }
        save_json("results.json", report)
        save_json("validation.json", extra)
        save_json("abi.json", tokens["reference"]["abi"])
        save_json("fixture.json", fixtures(client, samples[selected]))
        save_json("fixture-empty.json", fixtures(client, samples["empty"]))
        (ROOT / "Candidate.yul").write_text(tokens[selected]["yul"])
        (ROOT / "Params.sol").write_text(parameters(cfg))
        for key in ("runtime", "creation"):
            (ROOT / f"{key}.hex").write_text(tokens[selected][key] + "\n")
            for name, token in tokens.items():
                (ROOT / f"{name}.{key}.hex").write_text(token[key] + "\n")
        print(len(steps), "cases ×", len(samples), "contracts,", len(changes), "changed errors")
        print(len(extra["steps"]), "additional cases ×", len(validation), "contracts")
        print(report["totals"])


if __name__ == "__main__":
    main()

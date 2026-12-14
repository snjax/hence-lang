"""Compare the two token implementations behind the same proxy and a compiled Solidity proxy."""
import argparse
import csv
import hashlib
import io
from itertools import islice
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import token_proxy as sample
from run import MAX, chain, check_gas_schedule, hexfile, toolchain
from quota import ADMIN, FIRST, SECOND, PROXY, tx, hexword
from scenario import ZERO

HERE = toolchain.HERE
OUT = HERE / "results"
ROLES = {"first": FIRST, "second": SECOND, "proxy": PROXY}
FAMILIES = ("solc", "solar", "lithe")
GROUPS = ("read", "write", "upgrade", "revert")
BUILD_COUNT = 16  # Four optimizer budgets × four Solidity configurations.


def source(lang, token):
    """Keep the existing token logic, remove the initial issuance and set metadata."""
    code = (HERE / ("FixedToken." + lang)).read_text()
    if lang == "sol":
        start = code.index("    constructor()")
        end = code.index("\n    }", start) + len("\n    }")
    else:
        start = code.index("deploy()")
        end = code.index("\n}", start) + len("\n}")
    code = code[:start] + code[end:]
    assert "deploy()" not in code and "constructor()" not in code
    for key in ("name", "symbol"):
        old = json.dumps(sample.CONFIG[key])
        assert code.count(old) == 1
        code = code.replace(old, json.dumps(token[key]))
    return code


def implementations(token):
    with TemporaryDirectory() as tmp:
        for lang in ("sol", "lithe"):
            (Path(tmp) / ("FixedToken." + lang)).write_text(source(lang, token))
        out = {}
        for label, (init, runtime, selectors) in toolchain.builds("FixedToken", Path(tmp)):
            assert selectors == sample.SELECTORS, (label, selectors)
            out[label] = (bytes.fromhex(init), bytes.fromhex(runtime))
        assert len(out) == BUILD_COUNT + 1
        return out


def variants(bundle):
    images = tuple(tuple(hexfile(bundle / f"{role}.{kind}.hex") for kind in ("creation", "runtime"))
                   for role in ROLES)
    first, second = map(implementations, sample.TOKEN)
    proxy = {}
    # No third-party proxy for Lithe here. Its implementations use the shared proxy.
    for label, (init, runtime, selectors) in islice(toolchain.builds("TokenProxy"), BUILD_COUNT):
        assert selectors == {"upgrade()": sample.SWITCH}, (label, selectors)
        proxy[label] = (bytes.fromhex(init), bytes.fromhex(runtime))
    assert first.keys() == second.keys() and first.keys() - proxy.keys() == {"lithe/prague"}

    def loaded(runtime):
        prefix = bytes.fromhex("34600e5761") + len(runtime).to_bytes(2) + bytes.fromhex("8060125f395ff35b5f5ffd")
        return prefix + runtime, runtime

    assert all(loaded(rt) == (init, rt) for init, rt in images[:2])
    yield "candidate", "candidate", images
    for label in first:
        a, b = first[label], second[label]
        yield "shared", label, (loaded(a[1]), loaded(b[1]), images[2])
        if label in proxy:
            yield "compiled", label, (a, b, proxy[label])


def install(rpc, model, images):
    costs = {}
    for nonce, ((name, addr), (init, runtime)) in enumerate(zip(ROLES.items(), images, strict=True)):
        assert rpc.call("eth_getTransactionCount", ADMIN, "latest") == hex(nonce)
        msg = tx(ADMIN, "0x" + init.hex(), None, 2_000_000)
        assert rpc.query(dict(msg, value="0x1")) == (False, "0x"), name
        receipt = rpc.send(msg)
        assert receipt["status"] == "0x1" and receipt["contractAddress"] == addr, receipt
        assert rpc.call("eth_getCode", addr, "latest") == "0x" + runtime.hex()
        expected = [model.event("Transfer", ZERO, ADMIN, sample.SUPPLY)] if addr == PROXY else []
        assert chain.logs(receipt) == expected, receipt
        costs[name] = int(receipt["gasUsed"], 16)
    return costs


def exercise(rpc, images):
    selectors, model = sample.interface(rpc)
    creation = install(rpc, model, images)
    keys = chain.slots(rpc, model)
    all_keys = [hexword(MAX), *keys[0].values(), *keys[1].values()]
    assert len(set(all_keys)) == len(all_keys) == 21
    version = 0
    observations = []
    calls = {}

    def check(label):
        model.snapshot()
        chain.check_state(rpc, model, selectors, keys, label)
        assert rpc.call("eth_getStorageAt", PROXY, hexword(MAX), "latest") == hexword(version), label
        rpc.check([("eth_getStorageAt", [addr, key, "latest"], hexword(0))
                   for addr in (FIRST, SECOND) for key in all_keys], label)

    check("creation")
    for case in sample.history(model, selectors):
        data = case.encode(selectors)
        before = model.balances | model.allowances
        if case.method == "upgrade":
            ok, output, logs = case.sender == ADMIN and not case.value, "0x", []
        else:
            ok, output, logs = model.step(case)
        message = dict(tx(case.sender, data, gas=sample.LIMIT), value=hex(case.value))
        response = rpc.query(message)
        assert response == (ok, output), (case, response, ok, output)
        observations.append([case.label, case.sender, data, case.value, ok, output, logs, version])
        if case.sender == ZERO:
            continue
        if not case.value:
            sample.static(rpc, case, data, ok, output, before)
        receipt = rpc.send(message)
        assert receipt["status"] == hex(int(ok)) and chain.logs(receipt) == logs, (case, receipt)
        trace = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
        assert (not trace.get("error"), trace.get("output", "0x")) == (ok, output), (case, trace)
        if case.method == "upgrade":
            assert not trace.get("calls"), trace
            if ok:
                version = 1
                model.cfg = sample.TOKEN[version]
        else:
            child, = trace["calls"]
            assert child["type"] == "DELEGATECALL" and child["from"] == PROXY
            assert child["to"] == (FIRST, SECOND)[version] and child.get("input", "0x") == data
            assert not child.get("calls") and (not child.get("error"), child.get("output", "0x")) == (ok, output)
        check(case.label)
        group = ("revert" if not ok else "upgrade" if case.method == "upgrade" else
                 "read" if case.method in sample.VIEWS else "write")
        assert case.label not in calls
        calls[case.label] = (group, int(receipt["gasUsed"], 16))
    assert version == 1 and len(calls) == 115
    return creation, calls, observations


def trial(bundle):
    out = {}
    for mode, label, image in variants(bundle):
        out.setdefault((mode, image), []).append(label)
    assert len(out) > 2
    print(f"Measuring {len(out)} distinct images", flush=True)
    seen = None
    records = []
    for (mode, images), labels in out.items():
        print(mode, labels[0], flush=True)
        with chain.anvil() as rpc:
            check_gas_schedule(rpc)
            try:
                creation, calls, observed = exercise(rpc, images)
            except Exception as exc:
                raise RuntimeError((mode, labels)) from exc
        if seen is None:
            seen = observed
        assert observed == seen, labels
        records.append((mode, labels, images, creation, calls))
        print(sum(creation.values()), sum(v for _, v in calls.values()), flush=True)
    return records, hashlib.sha256(json.dumps(seen, separators=(",", ":")).encode()).hexdigest()


def report(bundle):
    tools = toolchain.activate()
    plan = json.loads((bundle / "plan.json").read_text())
    assert plan["sender"] == plan["admin"] == ADMIN and plan["nonce"] == 0
    assert all(plan[role] == address for role, address in ROLES.items())
    records, digest = trial(bundle)
    assert records[0][3] == {role: plan[role + "Gas"] for role in ROLES}
    case_names = list(records[0][-1])
    groups = [group for group, _ in records[0][-1].values()]
    builds = []
    for mode, labels, images, creation, calls in records:
        assert list(calls) == case_names and [group for group, _ in calls.values()] == groups
        artifacts = {}
        for role, pair in zip(ROLES, images, strict=True):
            artifacts[role] = {kind: [len(code), hashlib.sha256(code).hexdigest()]
                               for kind, code in zip(("creation", "runtime"), pair, strict=True)}
        builds.append(dict(mode=mode, labels=labels, artifacts=artifacts, deployment=creation,
                           calls=[cost for _, cost in calls.values()]))
    return dict(tools=tools, fork="cancun", history_sha256=digest, cases=case_names,
                groups=groups, builds=builds)


RAW = OUT / "token-proxy-configs.json"
SUMMARY = OUT / "token-proxy-comparison.tsv"
CALLS = OUT / "token-proxy-calls.tsv"


def validate(raw):
    assert raw["tools"] == {name: spec[0] for name, spec in toolchain.TOOLS.items()}
    assert raw["fork"] == "cancun" and len(bytes.fromhex(raw["history_sha256"])) == 32
    baseline = list(csv.DictReader((OUT / "token-proxy.tsv").read_text().splitlines(), delimiter="\t"))
    candidate, *others = raw["builds"]
    assert raw["cases"] == [row["case"] for row in baseline]
    assert len(set(raw["cases"])) == len(baseline) == len(raw["groups"]) == 115
    assert set(raw["groups"]) == set(GROUPS)
    assert [int(group != "revert") for group in raw["groups"]] == [int(row["success"]) for row in baseline]
    assert candidate["mode"] == "candidate" and candidate["labels"] == ["candidate"]
    assert candidate["calls"] == [int(row["receipt"]) for row in baseline]
    assert candidate["deployment"] == dict(first=206504, second=206480, proxy=105080)
    labels = {"shared": {}, "compiled": {}}
    for build in raw["builds"]:
        assert list(build["deployment"]) == list(build["artifacts"]) == list(ROLES)
        assert len(build["calls"]) == len(baseline)
        assert all(type(n) is int and n >= 21000 for n in [*build["calls"], *build["deployment"].values()])
        for pair in build["artifacts"].values():
            assert list(pair) == ["creation", "runtime"]
            assert all(0 < n <= 49152 and len(bytes.fromhex(h)) == 32 for n, h in pair.values())
    for build in others:
        if build["mode"] == "shared":
            assert build["artifacts"]["proxy"] == candidate["artifacts"]["proxy"]
            assert build["deployment"]["proxy"] == candidate["deployment"]["proxy"]
        group = labels[build["mode"]]
        for label in build["labels"]:
            assert label not in group
            group[label] = build
    expected = {f"{m}/{n}" for n in [1, 200, 10000, 1000000]
                for m in ("solc/legacy", "solc/viaIR", "solar/gas", "solar/size")}
    assert set(labels["shared"]) == expected | {"lithe/prague"} and set(labels["compiled"]) == expected
    for key in expected:
        for role in ("first", "second"):
            assert (labels["shared"][key]["artifacts"][role]["runtime"] ==
                    labels["compiled"][key]["artifacts"][role]["runtime"])


def tsv(rows):
    buf = io.StringIO()
    csv.writer(buf, delimiter="\t", lineterminator="\n").writerows(rows)
    return buf.getvalue()


def tables(raw):
    validate(raw)
    groups = raw["groups"]
    summary = [["mode", "metric", "n", "candidate", *FAMILIES, "candidate_minus_best", "best_config",
                "wins", "ties", "losses"]]
    calls = [["case", "group", "candidate", "shared", "shared_delta", "shared_config",
              "compiled", "compiled_delta", "compiled_config"]]
    candidate, *others = raw["builds"]
    for case, group, used in zip(raw["cases"], groups, candidate["calls"], strict=True):
        calls.append([case, group, used])
    for mode in ("shared", "compiled"):
        variants = [b for b in others if b["mode"] == mode]
        for i, row in enumerate(calls[1:]):
            best = min(variants, key=lambda b: b["calls"][i])
            gas = best["calls"][i]
            row.extend([gas, row[2] - gas, best["labels"][0]])

        def metric(name, items):
            # Compute totals per build before taking minima. Only the last three
            # columns count wins/ties/losses against per-transaction minima.
            data = [(b, items(b)) for b in variants]
            by_compiler = [min((sum(v) for b, v in data if any(label.startswith(f + "/")
                               for label in b["labels"])), default="-") for f in FAMILIES]
            best, values = min(data, key=lambda x: sum(x[1]))
            own = items(candidate)
            gaps = [g - min(v[i] for _, v in data) for i, g in enumerate(own)]
            summary.append([mode, name, len(own), sum(own), *by_compiler, sum(own) - sum(values),
                            best["labels"][0], sum(d < 0 for d in gaps), gaps.count(0), sum(d > 0 for d in gaps)])

        for role in ROLES:
            metric(role, lambda b: [b["deployment"][role]])
        metric("deploy", lambda b: list(b["deployment"].values()))
        for group in GROUPS:
            metric(group, lambda b: [g for g, kind in zip(b["calls"], groups, strict=True) if kind == group])
        metric("calls", lambda b: b["calls"])
        metric("total", lambda b: [*b["deployment"].values(), *b["calls"]])
    return {SUMMARY: tsv(summary), CALLS: tsv(calls)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", nargs="?", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--offline", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    if args.offline == bool(args.bundle):
        parser.error("provide a bundle or --offline")
    raw = json.loads(RAW.read_text()) if args.offline else report(args.bundle)
    files = tables(raw)
    files[RAW] = json.dumps(raw, indent=2) + "\n"
    for path, contents in files.items():
        if args.write:
            path.write_text(contents)
        elif path.read_text() != contents:
            raise ValueError(f"Changed result in {path}")
    print(files[SUMMARY], end="")


if __name__ == "__main__":
    main()

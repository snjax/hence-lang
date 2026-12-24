"""Exercise request-only Fixed projects without giving the compiler any Anvil receipts."""
import argparse
from hashlib import sha256
import json
from shutil import copytree
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import fixed_project as project
from fixed_project_replay import gas_column

ROOT = project.views.fixed.ROOT
EXAMPLES = ROOT / "examples/fixed"
# Unused address. Every duplicate is charged, with no offsetting warm reads.
ACCESS = [dict(address=f"0x{27:040x}", storageKeys=[f"0x{k:064x}" for k in (8, 0, 8)]),
          dict(address=f"0x{27:040x}", storageKeys=[])]
ACCESS_FEE = 2 * 2400 + 3 * 1900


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
        if "accessList" in r:
            entry["accessList"] = r["accessList"]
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
    network, checks, applied = replay.continuations(
        0, plan.rules.tokens, plan.indices, ["clientArgs", "peerArgs"], {1: " false"},
        "Client.certified", "native_decide", ["Customer", "Asset"])
    assert "ProjectSymbolic.AutomaticAfter " in network and "trace0Checked.2.1 " in applied
    assert "theorem trace0Ready " in checks
    for field in plan.rules.tokens:
        address = replay.workload.addresses[field]
        assert f"startedDomain trace0 {address} _root_.Asset.methods rd1 wr1" in network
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

    def listed(access):
        altered = rows.copy()
        for idx in (0, i):
            altered[idx] = rows[idx] | dict(accessList=access)
        journal.write_text(json.dumps(altered))
        return project.read(source).history

    assert listed([]).steps == replay.steps
    changed = listed(ACCESS)
    assert changed.workload.digest != replay.workload.digest
    for idx, suffix in ((0, "⟩"), (i, "")):
        assert replay.steps[idx].endswith("[]" + suffix)
        expected = replay.steps[idx].removesuffix("[]" + suffix) + "[(27, [8, 0, 8]), (27, [])]" + suffix
        assert changed.steps[idx] == expected
        for bad in (None, {}, [dict(ACCESS[0], address="0xaa")], [dict(ACCESS[0], storageKeys=["0x00"])],
                    [dict(ACCESS[0], extra=True)], [dict(ACCESS[0], storageKeys=None)]):
            altered = rows.copy()
            altered[idx] = rows[idx] | dict(accessList=bad)
            reject(json.dumps(altered).encode())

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
    report_checks(replay, oracle, expected_scopes(oracle, manifest["history"]["clientRole"]))


def frame_inputs(folder):
    """ThreePool can list keys at deployment, never on a raw frame budget."""
    from verify_three_pool import scenario
    data = json.loads((ROOT / "examples/pools/ThreePool.requests.json").read_bytes())
    path = folder / "frames.json"
    data["deployments"][0]["accessList"] = ACCESS
    path.write_text(json.dumps(data))
    deploy, _ = scenario(None, path)
    assert deploy.steps[0].endswith(", [(27, [8, 0, 8]), (27, [])]⟩")
    assert deploy.steps[1].endswith(", []⟩")
    for value in (None, [], ACCESS):
        data["requests"][0]["accessList"] = value
        path.write_text(json.dumps(data))
        try:
            scenario(None, path)
        except ValueError as err:
            assert "accessList require gasPrice" in str(err)
        else:
            raise AssertionError("accepted accessList on an unpriced frame")
    data["requests"][0].update(gasPrice=1, keep=True)
    path.write_text(json.dumps(data))
    _, frames = scenario(None, path)
    first = frames[0][0]
    assert first.startswith("ServiceReplay.Request.funded ")
    assert first.count("[(27, [8, 0, 8]), (27, [])]") == 2
    assert "EVM.Deployment.accessFee" in first


def expected_scopes(oracle, client):
    """Independent ERC-20 decoding of the well-formed Anvil fixture calls."""
    roles = {r["to"]: r["role"] for r in oracle if r["type"] == "CREATE"}
    by_role = {name: dict(requests=0, allowances=set()) for name in roles.values()}
    for row in oracle:
        if row["type"] == "CREATE":
            continue
        for call in [row, *row["children"]]:
            stats = by_role[roles[call["to"]]]
            stats["requests"] += 1
            data, sender = call["input"], call["from"]
            first = "0x" + data[34:74]
            if data.startswith("0x23b872dd") and len(data) >= 202:  # transferFrom
                stats["allowances"].add((first, sender))
            elif data.startswith("0x095ea7b3") and len(data) >= 138:  # approve
                stats["allowances"].add((sender, first))
            elif data.startswith("0xdd62ed3e") and len(data) >= 138:  # allowance
                stats["allowances"].add((first, "0x" + data[98:138]))

    def sorted_keys(pairs):
        return [list(key) for key in sorted(pairs)]

    def image(selected):
        keys = set().union(*(s["allowances"] for s in selected.values()))
        return dict(requests=sum(s["requests"] for s in selected.values()), allowances=sorted_keys(keys),
                    roles={name: s | dict(allowances=sorted_keys(s["allowances"])) for name, s in selected.items()})

    return dict(client=image({client: by_role.pop(client)}), provider1=image(by_role))


def report_checks(replay, oracle, expected):
    """Misattributed keys or calls must not reach published metadata."""
    records = [dict(children=len(r["children"])) for r in oracle]
    domains = [[dict(target=int(replay.workload.addresses[role], 16),
                     allowances=[[int(x, 16), int(y, 16)] for x, y in entry["allowances"]],
                     requests=entry["requests"]) for role, entry in scope["roles"].items()]
               for scope in expected.values()]

    def collect(rows):
        replay.collect("HENCE_PROJECT " + json.dumps(records) + "\nHENCE_DOMAINS " + json.dumps(rows))

    collect(domains)
    assert json.loads(json.dumps(replay.domains)) == expected
    for malformed in (domains[::-1], [domains[0], domains[1][1:]],
                      [domains[0] * 2, domains[1]],
                      [[domains[0][0] | dict(requests=0)], domains[1]],
                      [[domains[0][0] | dict(allowances=[[1, 2]])], domains[1]]):
        try:
            collect(malformed)
        except ValueError:
            continue
        raise AssertionError(malformed)


def distinct_images(source, journal):
    """Keep independent providers apart even if their DSL contract names agree."""
    from fixed_project_replay import InputReplay
    from test_fixed_pair_variants import inputs as fixtures
    plan = project.read(source)
    fields, ids = plan.rules.tokens, [1, 2, 1]
    history = InputReplay(journal, "market", fields, ids)
    items = fixtures()
    program, name, files = items[1]
    items.append((program, name, files | {"runtime.hex": files["runtime.hex"] + "00"}))
    _, claim, proof, binding, _ = project.link.assemble(items, fields, ids, "native", [],
                                                        rules=plan.rules, observed=history)
    assert claim.count("Batch.PairScope.Minimal ") == 2
    assert "ProjectSymbolic.StaticAdmission init0 image0 [(init1, image1), (init2, image2)]" in claim
    assert "List.all_nil, leaf1, leaf2, Bool.and_self" in proof
    assert "ProjectSymbolic.Automatic init0 image0 [(init1, image1), (init2, image2)]" in claim
    for pos, i in enumerate(ids):
        assert f"providerDomain peer{pos}.addr _root_.Provider{i}DSL.Token.methods rd{i} wr{i}" in claim
        addr = history.workload.addresses[fields[pos]]
        assert f"startedDomain trace0 {addr} _root_.Provider{i}DSL.Token.methods rd{i} wr{i}" in claim
    assert "def clientInputs" not in claim and binding.count("ProjectReplay.scopeReport ") == 3
    for i in (1, 2):
        assert f"def peerInputs{i} := ProjectReplay.requests trace0 {i}" in claim
        assert f"rd{i} wr{i} peerInputs{i} (ProjectReplay.requests trace0 {i})" in claim
        assert f"theorem mixed{i}Observed : Asset.MixedComplete" in proof
    try:
        project.link.assemble([*items[:2], items[1]], fields, ids, "native", [],
                              rules=plan.rules, observed=history)
    except ValueError as error:
        assert "ambiguous provider models" in str(error)
    else:
        raise AssertionError("two distinct provider models for the same runtime")


def child_only(folder, oracle):
    """Only the child of the failed seed contributes a key, even with malformed direct calls."""
    spec = json.loads((folder / "Pool.json").read_bytes())
    records = json.loads((folder / "PoolRequests.json").read_bytes())
    source, journal = folder / "Child.json", folder / "ChildRequests.json"
    spec["history"]["file"] = journal.name
    source.write_text(json.dumps(spec))
    creators = [r for r in records if "role" in r]
    pool = creators[-1]["to"]
    seed = next(r for r, t in zip(records, oracle, strict=True) if t["ok"] and t["children"])
    assert seed["to"] == pool
    # Neither the truncated client request nor the dirty address word on
    # the provider may turn into a valid (owner, spender) pair.
    short = seed | dict(input="0xdd62ed3e" + "00" * 63)
    dirty = seed | dict(to=creators[0]["to"], input="0xdd62ed3e01" + "00" * 63)
    creators[1]["accessList"] = ACCESS
    journal.write_text(json.dumps([*creators, short, short | dict(accessList=ACCESS), dirty, seed]))
    out = folder / "Child"
    command("build", source, out)
    history = json.loads((out / "project.json").read_bytes())["history"]
    assert history["nested"] == 1
    txs = history["execution"]
    assert all(row["status"] == "reverted" and row["logs"] == 0 for row in txs[-4:])
    # Same Token initialization and same malformed call, with and without a list.
    for a, b in ((txs[0], txs[1]), (txs[-4], txs[-3])):
        assert b == a | dict(gasUsed=a["gasUsed"] + ACCESS_FEE)
    scope = history["scopes"]
    assert scope["client"]["allowances"] == []
    assert scope["provider1"]["allowances"] == [[seed["from"], pool]]
    assert scope["provider1"]["roles"]["coinX"]["requests"] == 2
    assert scope["provider1"]["roles"]["coinY"] == dict(requests=0, allowances=[])
    narrow = folder / "other.json"
    narrow.write_text(json.dumps(dict(allowances=[[seed["from"], creators[0]["to"]]])))
    source.write_text(json.dumps(spec | dict(peerScope=narrow.name)))
    command("build", source, folder / "narrow", failure="history exceeds allowance scope")


def command(action, source, out, failure=None):
    proc = subprocess.run([sys.executable, "-B", "scripts/hence_alpha.py", action, source, out,
                           "--trust", "native", "--engine", "project"], cwd=ROOT, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if failure:
        assert proc.returncode and failure in proc.stdout and not out.exists(), proc.stdout[-2000:]
    else:
        assert not proc.returncode and "computed and checked" in proc.stdout, proc.stdout[-2000:]


def reject_changed_domain(reference, before, after):
    """Check the address and prefix even against a recomputed source digest."""
    with TemporaryDirectory() as tmp:
        candidate = copytree(reference, Path(tmp) / "copy")
        cert = candidate / "Linked.lean"
        text = cert.read_text()
        assert before in text
        cert.write_text(text.replace(before, after, 1))
        audit = cert.with_suffix(".lean.trust.json")
        facts = json.loads(audit.read_bytes())
        facts["sourceProofSHA256"] = sha256(cert.read_bytes()).hexdigest()
        audit.write_text(json.dumps(facts, indent=2, sort_keys=True) + "\n")
        try:
            project.compare(reference, candidate)
        except ValueError as err:
            assert "Linked.lean differs from independent rebuild" in str(err), err
        else:
            raise AssertionError(f"accepted {before!r} changed to {after!r}")


def compare(out, journal, oracle, name):
    # The independent Anvil receipt and gas files are an oracle for the test only.
    gas = ROOT / ("bench/results/project_" + name.lower()) / "gas.tsv"
    used = gas_column(gas.read_bytes(), name, len(oracle))
    delivery = json.loads((out / "project.json").read_bytes())
    info = delivery["history"]
    assert info["scopes"] == expected_scopes(oracle, name.lower())
    assert delivery["peerScopeSource"] == "execution"
    assert delivery["peerScopeRequests"] == info["scopes"]["provider1"]["requests"]
    if name == "Market":
        assert delivery["clientScopeSource"] == "scalar"
        assert delivery["checks"]["scoped"]["peerScopeSource"] == "explicit"
    else:
        assert delivery["clientScopeSource"] == "execution"
        assert delivery["clientScopeRequests"] == info["scopes"]["client"]["requests"]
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
        assert audit["theorem"] == "Hence.Request.delivered"
        assert audit["sourceProofSHA256"] == sha256(cert.read_bytes()).hexdigest()
        assert {entry["provider"] for entry in audit["additional"]} == {"native_decide"}
        text = cert.read_text()
        assert "ProjectSymbolic.StaticAdmission init0 image0" in text
        assert "ProjectSymbolic.Automatic init0 image0" in text and "ProjectSymbolic.automatic " in text
        assert text.count("ProjectSymbolic.providerDomain ") == (2 if name == "Pool" else 3)
        assert "ProjectSymbolic.AutomaticAfter init0 image0" in text and "trace0Checked.2.1" in text
        assert text.count("ProjectSymbolic.startedDomain trace0 ") == (2 if name == "Pool" else 3)
        for role in info["scopes"]["provider1"]["roles"]:
            address = info["addresses"][role]
            assert f"startedDomain trace0 {address} _root_.Provider1DSL.Token.methods rd1 wr1" in text
        for i in range(2 if name == "Pool" else 3):
            assert f"providerDomain peer{i}.addr _root_.Provider1DSL.Token.methods rd1 wr1" in text
        assert "ProjectSymbolic.staticAdmission " in text and "fixed routed supplied" in text
        if cert.stem == "Linked":
            assert "def peerInputs1 := ProjectReplay.requests trace0 1" in text
            assert text.count("Batch.PairScope.Minimal ") == (2 if name == "Pool" else 1)
            assert "Asset.mixedProvider " in text and "Asset.mixedScopedProvider " in text
        else:
            assert "Batch.PairScope.Contains " in text and "Batch.PairScope.Minimal " not in text
        assert all(token in text for token in ("ProjectNetwork.Replayed", "trace0Result.isSome = true",
                                                "ProjectReplay.execute", "ProjectReplay.firstDivergence"))
    reject_changed_domain(out, "providerDomain peer0.addr ", "providerDomain peer1.addr ")
    reject_changed_domain(out, "startedDomain trace0 ", "startedDomain [] ")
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
        frame_inputs(folder)
        for name in ("Pool", "Market"):
            source, journal, oracle = inputs(folder, name)
            fast(source, journal, oracle)
            if name == "Market":
                distinct_images(source, journal)
            if args.linked:
                out = folder / name
                command("build", source, out)
                compare(out, journal, oracle, name)
                command("verify", source, out)
                if name == "Pool":
                    child_only(folder, oracle)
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

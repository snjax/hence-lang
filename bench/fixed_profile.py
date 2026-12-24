"""Measure checked Fixed or auto packages and ABI-equivalent reference histories on Cancun Anvil."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from auto_compare import ROOT, digest
from inventory import raw
from run import MAX, chain, check_gas_schedule, execute, hexfile, isolated, toolchain, word

SOURCES = toolchain.HERE / "fixed_profile"
RESULTS = toolchain.HERE / "results"
CONTRACTS = ("Count", "Buckets")
VIEWS = {"count": "total", "manager": "manager", "available": "left", "pending": "right"}
TOTAL = 1_000_000


def package(name, path, verify, engine, *, expected_calls=None, call_weights=None, allow_constructor_suffix=False,
            optimize=False):
    extension = "lean" if engine == "fixed" else "hence"
    src = ROOT / f"examples/{engine}/{name}.{extension}"
    options = [] if expected_calls is None else ["--expected-calls", str(expected_calls)]
    if allow_constructor_suffix and not verify:
        options.append("--allow-constructor-suffix")
    if optimize and not verify:
        options.append("--optimize")
    for method, count in (call_weights or {}).items():
        options.extend(["--call-weight", f"{method}={count}"])
    subprocess.run([sys.executable, ROOT / "scripts/hence_alpha.py", "verify" if verify else "build",
                    src, path, "--engine", engine, "--trust", "native", *options], check=True, cwd=ROOT)
    if engine == "auto":
        assert (path / "source.hence").read_bytes() == src.read_bytes()
        plan = json.loads((path / "plan.json").read_bytes())
        assert plan["slots"] == {"total": 0} and not plan["derived"]
    trust = json.loads((path / "trust.json").read_bytes())
    assert trust["policy"] == "native" and trust["theorem"] == "Hence.Request.delivered"
    assert all(item["provider"] == "native_decide" for item in trust["additional"])
    return (digest(src.read_bytes()), len(trust["additional"]), json.loads((path / "abi.json").read_bytes()),
            hexfile(path / "creation.hex"), hexfile(path / "runtime.hex"))


def canonical(items):
    # An omitted Solidity constructor is an implicit nonpayable no-argument one.
    constructors = [x for x in items if x["type"] == "constructor"]
    assert len(constructors) <= 1
    for c in constructors:
        assert c["stateMutability"] == "nonpayable" and not c["inputs"] and not c.get("outputs")
    return sorted((x["type"], x["name"], tuple((p["type"], p.get("indexed")) for p in x["inputs"]),
                   tuple(o["type"] for o in x.get("outputs", [])), x.get("stateMutability"), x.get("anonymous"))
                  for x in items if x["type"] != "constructor")


def with_lock(name, ext, text):
    """Extra reference build with the same transient policy used by the Fixed backend."""
    if ext == "sol":
        modifiers = """
    uint256 transient private locked;
    modifier readable() { require(locked == 0); _; }
    modifier writable() { require(locked == 0); locked = 1; _; locked = 0; }
"""
        start = f"contract {name} {{"
        return (text.replace(start, start + modifiers)
                .replace("external view returns", "external view readable returns")
                .replace("external {", "external writable {"))
    out = []
    writing = False
    for line in text.splitlines():
        if line.startswith("storage is record "):
            out.append("transient storage guard is record { locked : bool; }")
        check = "  if transient.guard.locked then { const err : bytes := 0x; forward err; }"
        if line.startswith("external view "):
            header, expr = line.split(" is ")
            if not header.endswith(" raises forwarded"):
                header += " raises forwarded"
            out += [header + " is {", check, "} with " + expr]
        elif line.startswith("external function "):
            assert line.endswith(" is {")
            writing = True
            out += [line, check, "  transient.guard.locked := true;"]
        elif writing and line == "}":
            writing = False
            out += ["  transient.guard.locked := false;", line]
        else:
            out.append(line)
    assert not writing
    return "\n".join(out)+"\n"


def references(name, lock, abi, tags, *, sources=SOURCES, normalize=canonical):
    def check(other):
        assert normalize(other) == normalize(abi), (other, abi)
    files = {}
    with TemporaryDirectory() as tmp:
        for ext in ("sol", "lithe"):
            file = f"{name}.{ext}"
            text = (sources / file).read_text()
            if lock:
                text = with_lock(name, ext, text)
            (Path(tmp)/file).write_text(text)
            files[ext] = digest(text.encode())
        images = {}
        for label, (init, rt, actual) in toolchain.builds(name, Path(tmp), check_abi=check):
            assert actual == tags, (actual, tags)
            images.setdefault((bytes.fromhex(init), bytes.fromhex(rt)), []).append(label)
        assert len({l for ls in images.values() for l in ls}) == 17
        return files, images


def history(name, tags, users, topic):
    """Independent expected observations, indexed by transaction name."""
    accounts = [int(x, 16) for x in users]
    s = dict(total=0) if name == "Count" else dict(manager=accounts[0], left=TOTAL, right=0, reserve=0)
    initial = s.copy()
    cases = {}

    def add(key, data, status=False, *, result=None, logs=None, sender=0, value=0, mode="invalid"):
        assert key not in cases
        cases[key] = dict(input="0x"+data.hex(), sender=sender, value=value, status=status, mode=mode,
                          output=raw(result) if result is not None else "0x", logs=logs or [], state=s.copy())

    def call(key, m, *args, sender=0, tail=b""):
        actor = accounts[sender]
        data = tags[m] + b"".join(map(word, args)) + tail
        if m in VIEWS:
            add(key, data, True, result=s[VIEWS[m]], sender=sender, mode="view")
            return
        event, ok = None, True
        if m == "increase":
            total = s["total"] + args[0]
            ok = total <= MAX
            if ok:
                s["total"] = total
        elif actor != s["manager"]:
            ok = False
        elif m == "move":
            n, = args
            ok = n <= s["left"] and n+s["right"] <= MAX
            if ok:
                s["left"] -= n
                s["right"] += n
                event = (actor, s["right"])
        elif m == "appoint":
            s["manager"], = args
            event = (s["manager"], s["right"])
        elif m == "rotateLeft":
            s["left"], s["right"], s["reserve"] = s["right"], s["reserve"], s["left"]
        else:
            assert m == "rotateRight"
            event = (actor, s["right"])
            s["left"], s["right"], s["reserve"] = s["reserve"], s["left"], s["right"]
        if name == "Buckets":
            assert s["left"] + s["right"] + s["reserve"] == TOTAL
        logs = [dict(topics=[topic, raw(event[0])], data=raw(event[1]))] if event else []
        add(key, data, ok, sender=sender, logs=logs, mode="update")

    if name == "Count":
        call("initial", "count")
        call("increase.first", "increase", 1)
        call("increase.overflow", "increase", MAX, sender=1)
        call("increase.repeat", "increase", 12, tail=b"\xff\x00", sender=1)
        call("increase.noop", "increase", 0)
        call("increase.boundary", "increase", MAX-13)
        call("increase.overflowAtMax", "increase", 1)
        call("final", "count", sender=1, tail=b"\x01")
    else:
        call("manager.initial", "manager")
        call("available.initial", "available")
        call("pending.initial", "pending")
        call("move.unauthorized", "move", 1, sender=1)
        call("move.first", "move", 123)
        call("move.excess", "move", TOTAL-122)
        call("move.max", "move", MAX)
        call("move.noop", "move", 0)
        call("move.repeat", "move", 234, tail=b"\xff\x00")
        call("rotateLeft.unauthorized", "rotateLeft", sender=1)
        call("rotateRight.unauthorized", "rotateRight", sender=1)
        call("rotateRight.ok", "rotateRight")
        call("rotateLeft.ok", "rotateLeft")
        call("appoint.unauthorized", "appoint", accounts[1], sender=1)
        call("appoint.handover", "appoint", accounts[1], tail=b"\x01")
        call("manager.changed", "manager", tail=b"\xff")
        call("move.former", "move", 1)
        call("move.all", "move", TOTAL-357, sender=1)
        call("move.empty", "move", 1, sender=1)
        call("pending.final", "pending", sender=1)
        call("available.final", "available", sender=1)
        add("appoint.dirty", tags["appoint"]+word((1 << 160)+accounts[0]), sender=1)
        call("appoint.zero", "appoint", 0, sender=1)
        call("manager.zero", "manager")
    for m, tag in tags.items():
        full = tag + (b"" if m in VIEWS or m.startswith("rotate") else word(0))
        add(m+".short", full[:-1])
        add(m+".value", full, value=1)
    assert b"\xff"*4 not in tags.values()
    add("unknown", b"\xff"*4+word(MAX))
    add("empty", b"")
    return initial, cases


def submit(rpc, tx, case):
    expected = (case["status"], case["output"])
    if not case["logs"]:
        return execute(rpc, tx, expected)
    assert rpc.query(tx) == expected
    receipt = rpc.send(tx)
    assert receipt["status"] == "0x1" and expected == (True, "0x")
    frame = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
    assert frame.get("output", "0x") == "0x" and not frame.get("calls") and "error" not in frame
    assert all(x["address"] == tx["to"] for x in receipt["logs"])
    assert [dict(topics=x["topics"], data=x["data"]) for x in receipt["logs"]] == case["logs"]
    return receipt


def static_observation(rpc, tx, helper, case, kind):
    # Wrap STATICCALL only for the trace, keeping the target's msg.sender.
    code = "0x365f5f375f5f365f73" + tx["to"][2:] + "620f4240fa5000"
    wrapper = dict(tx, to=tx["from"])
    wrapper["from"] = helper
    trace = rpc.call("debug_traceCall", wrapper, "latest",
                     {"tracer": "callTracer", "stateOverrides": {tx["from"]: {"code": code}}})
    child, = trace["calls"]
    assert child["type"] == "STATICCALL" and child["to"] == tx["to"] and not child.get("calls")
    assert child["from"] == tx["from"] and child["input"] == tx["data"]
    assert child.get("output", "0x") == case["output"]
    error = child.get("error")
    if case["status"]:
        assert error == (None if case["mode"] == "view" else "StateChangeDuringStaticCall"), child
    elif kind == "auto" and case["mode"] == "update":
        # Both overflows have a static-violation outcome in the scalar model.
        assert error == "StateChangeDuringStaticCall", child
    elif kind in ("fixed", "accounts", "guarded") and case["mode"] == "update":
        # A reverted guard write can be eliminated by the optimizer.
        assert error in ("StateChangeDuringStaticCall", "execution reverted"), child
    else:
        assert error == "execution reverted", child
    return error


def measure(rpc, users, tags, initial, cases, init, rt, kind, *, checks=None):
    deploy = dict(data="0x"+init.hex(), gas=hex(2_000_000))
    deploy["from"] = users[0]
    extra = rpc.query(dict(deploy, data=deploy["data"]+"ff"))
    assert extra in ((True, "0x"+rt.hex()), (False, "0x"))
    bad = execute(rpc, dict(deploy, value="0x1"), (False, "0x"))
    good = execute(rpc, deploy, (True, "0x"+rt.hex()))
    address = good["contractAddress"]
    assert rpc.call("eth_getCode", address, "latest") == "0x"+rt.hex()

    def check(state):
        reads = [("eth_getStorageAt", [address, raw(i), "latest"], raw(v))
                 for i, v in enumerate(state.values())]
        reads.append(("eth_getBalance", [address, "latest"], "0x0"))
        for m, key in VIEWS.items():
            if m in tags:
                reads.append(("eth_call", [dict(to=address, data="0x"+tags[m].hex()), "latest"], raw(state[key])))
        rpc.check(reads, "all slots, views and balance")

    if checks is not None:
        check = checks(rpc, address, tags, initial, kind)
    check(initial)
    gas, transient, exceptions = {}, {}, []
    for key, case in cases.items():
        tx = dict(to=address, data=case["input"], value=hex(case["value"]), gas=deploy["gas"])
        tx["from"] = users[case["sender"]]
        if not case["value"]:
            error = static_observation(rpc, tx, users[2], case, kind)
            if error == "StateChangeDuringStaticCall":
                exceptions.append(key)
        trace = rpc.call("debug_traceCall", tx, "latest",
                         {"disableMemory": True, "disableStack": True, "disableStorage": True})
        assert trace["structLogs"] and trace["failed"] != case["status"]
        receipt = submit(rpc, tx, case)
        check(case["state"])
        gas[key] = int(receipt["gasUsed"], 16)
        transient[key] = sum(x["gasCost"] for x in trace["structLogs"] if x["op"] in ("TLOAD", "TSTORE"))
        if kind == "local":
            assert not transient[key]
    return dict(init_bytes=len(init), runtime_bytes=len(rt), init_sha256=digest(init),
                runtime_sha256=digest(rt), deploy_value=int(bad["gasUsed"], 16),
                deploy=int(good["gasUsed"], 16), gas=gas, transient=transient,
                static_exceptions=exceptions, accepts_extra_init_byte=extra[0])


def compare(rpc, name, package, engine, *, extra=None, policies=("local", "guarded"),
            history=history, checks=None, sources=SOURCES):
    source, native, abi, init, rt = package
    users = rpc.call("eth_accounts")[:3]
    ids = {}
    for item in abi:
        if item["type"] == "function":
            sig = item["name"]+"("+",".join(x["type"] for x in item["inputs"])+")"
            ids[sig] = rpc.keccak(sig.encode())[2:10]
    tags = {sig.split("(")[0]: bytes.fromhex(v) for sig, v in ids.items()}
    initial, cases = history(name, tags, users, rpc.keccak(b"Updated(address,uint256)"))
    rows, hashes = [], {engine: source}

    def run(kind, images):
        for (start, code), labels in images.items():
            with isolated(rpc):
                try:
                    result = measure(rpc, users, tags, initial, cases, start, code, kind, checks=checks)
                except Exception:
                    print(name, kind, labels, file=sys.stderr)
                    raise
            rows.append(dict(kind=kind, labels=labels, **result))
    run(engine, {(init, rt): [engine]})
    if extra:
        run(engine, extra)
    for kind in policies:
        hashes[kind], images = references(name, kind == "guarded", abi, ids, sources=sources)
        run(kind, images)
    return dict(source_sha256=hashes, native_decide_facts=native, selectors=ids, users=users,
                initial=initial, cases=cases, measurements=rows)


def summary(contracts, engine):
    """One compiler setting for the complete history (excluded failed deployment)."""
    lines = [f"contract\tpolicy\tsetting\truntime_B\tdeploy\tviews\tupdates\treverts\tall_gas\t{engine}_minus_setting"]
    for name, test in contracts.items():
        best = {}
        for row in test["measurements"]:
            gas = dict(view=0, update=0, revert=0)
            for k, g in row["gas"].items():
                case = test["cases"][k]
                gas[case["mode"] if case["status"] else "revert"] += g
            total = row["deploy"] + sum(gas.values())
            for label in row["labels"]:
                key = row["kind"], label.split("/")[0]
                rank = total, row["runtime_bytes"], label
                if key not in best or rank < best[key][0]:
                    fields = [name, key[0], label, row["runtime_bytes"], row["deploy"], *gas.values(), total]
                    best[key] = rank, fields
        candidate = best[engine, engine][0][0]
        for rank, fields in best.values():
            lines.append("\t".join(map(str, fields + [candidate - rank[0]])))
    return "\n".join(lines)+"\n"


def calls(contracts, engine, *, variants=()):
    """Independent minima per transaction, reported separately for each lock policy."""
    columns = [(policy, kind) for policy in ("local", "guarded") for kind in ("solc", "solar", "lithe")]
    rows = ["\t".join(["contract", "transaction", "outcome", engine, engine+"_transient",
                       *(engine+"_"+v for v in variants), *(p+"_"+k for p, k in columns),
                       engine+"_minus_local_best", engine+"_minus_guarded_best"])]
    for name, test in contracts.items():
        cases = test["cases"]
        for key in ("deploy", "deploy_value", *cases):
            best = {}
            for row in test["measurements"]:
                gas = row["gas"][key] if key in cases else row[key]
                for label in row["labels"]:
                    which = row["kind"], label.split("/")[0]
                    best[which] = min(gas, best.get(which, gas))
                    if which == (engine, engine):
                        lock = row["transient"].get(key, 0)
            ok = key == "deploy" or key in cases and cases[key]["status"]
            ref = [best[col] for col in columns]
            candidate = best[engine, engine]
            rows.append("\t".join(map(str, [name, key, "success" if ok else "revert", candidate, lock,
                                            *(best[engine, v] for v in variants), *ref,
                                            candidate - min(ref[:3]), candidate - min(ref[3:])])))
    return "\n".join(rows)+"\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    flags = parser.add_mutually_exclusive_group(required=True)
    flags.add_argument("--write", action="store_true")
    flags.add_argument("--check", action="store_true")
    parser.add_argument("--packages", type=Path, help="verify existing packages here instead of rebuilding")
    parser.add_argument("--engine", choices=("fixed", "auto"), default="fixed",
                        help="fixed runs Count and Buckets. auto runs scalar Count.")
    args = parser.parse_args()
    names = CONTRACTS if args.engine == "fixed" else ("Count",)
    out = RESULTS / ("fixed_profile" if args.engine == "fixed" else "auto_count")
    if not __debug__:
        parser.error("assertions must be enabled")
    versions = toolchain.activate()
    with TemporaryDirectory() as tmp:
        folder = args.packages.resolve() if args.packages else Path(tmp)
        packages = {n: package(n, folder/n, args.packages is not None, args.engine) for n in names}
        with chain.anvil() as rpc:
            check_gas_schedule(rpc)
            contracts = {n: compare(rpc, n, p, args.engine) for n, p in packages.items()}
    report = dict(tools=versions, hardfork="Cancun", contracts=contracts)
    if args.engine == "auto":
        # Auto and Fixed histories must stay comparable, including the actual
        # reference images, their exceptional static outcomes and gas.
        baseline = json.loads((RESULTS / "fixed_profile/measurements.json").read_bytes())
        assert versions == baseline["tools"] and report["hardfork"] == baseline["hardfork"]
        for name, test in contracts.items():
            other = baseline["contracts"][name]
            for key in ("selectors", "users", "initial", "cases"):
                assert test[key] == other[key], (name, key)
            assert list(test["cases"]) == list(other["cases"])
            for policy in ("local", "guarded"):
                assert test["source_sha256"][policy] == other["source_sha256"][policy]
            assert test["measurements"][1:] == other["measurements"][1:], name
    table = summary(contracts, args.engine)
    print(table, end="")
    for file, text in [("measurements.json", json.dumps(report, indent=2)+"\n"), ("summary.tsv", table),
                       ("calls.tsv", calls(contracts, args.engine))]:
        path = out / file
        if args.write:
            out.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        elif path.read_text() != text:
            raise SystemExit(f"measurement differs from {path}")


if __name__ == "__main__":
    main()

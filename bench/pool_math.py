"""Measure one four-selector PoolMath image and verify each frame price on Cancun."""
import argparse
import hashlib
import json
from pathlib import Path

from audit import check_source
from report import check_report, snapshot
from run import (MAX, OPERATIONS, cases, chain, check_gas_schedule, execute, hexfile,
                 intrinsic, isolated, oracle, toolchain, word)

# Average can carry in its numerator. Its output always fits. For the other
# methods reuse the single-operation edges, with a common first call (7,3).
METHODS = {"average": (lambda x, y: (x+y)//2, "ok", None,
                       [(7, 3), (0, 0), (1, 0), (0, 1), (MAX, 0), (0, MAX),
                        (MAX, 1), (1, MAX), (MAX, MAX-1), (MAX, MAX), (1 << 255, 1 << 255)], [])}
for name, op in [("difference", "sub"), ("total", "add"), ("ratio", "div")]:
    func, _, reason, valid, bad = OPERATIONS[op]
    METHODS[name] = (func, "ok", reason, [(7, 3), *valid[1:]], bad)


def vectors(ids):
    for name, spec in METHODS.items():
        selector = ids[name]
        for label, data, value in cases(selector, spec):
            if label == "unknown":
                assert data[:4] not in ids.values()
            elif label == spec[2]:
                yield name, label + "Tail", data + b"\x00\xff", value
            yield name, label, data, value


def route(routing, data):
    # CALLDATALOAD pads a truncated selector on the right.
    selector = int.from_bytes(data[:4].ljust(4, b"\0"), "big")
    key = selector >> routing["shift"] if "shift" in routing else selector * routing["multiplier"]
    return (key & routing["mask"]) >> 4


def price(meter, name, data, value, ok):
    method = meter["methods"][name]
    if ok:
        return method["successFrame"]
    if "routing" in meter:
        routing = meter["routing"]
        if "invalid" in routing and (value or len(data) < 68):
            return routing["invalid"]
        return routing["refusal"][route(routing, data)]
    if value or len(data) < 68:
        return meter["invalid"]
    if data[:4] != method["selector"].to_bytes(4, "big"):
        return meter["unknown"]
    return method["revertFrame"]


def boundary(rpc, tx, expected, used):
    low = rpc.send(dict(tx, gas=hex(used-1)))
    assert low["status"] == "0x0" and int(low["gasUsed"], 16) == used-1 and not low["logs"]
    trace = rpc.call("debug_traceTransaction", low["transactionHash"], {"tracer": "callTracer"})
    assert trace["error"] == "out of gas" and not trace.get("calls"), trace
    enough = execute(rpc, dict(tx, gas=hex(used)), expected)
    assert int(enough["gasUsed"], 16) == used


def digest(data):
    return hashlib.sha256(data).hexdigest()


def measure(rpc, init, code, ids, meter=None):
    base = {"from": rpc.call("eth_accounts")[0], "gas": hex(1_000_000)}
    tx = dict(base, data="0x" + init.hex())
    failed = execute(rpc, dict(tx, value="0x1"), (False, "0x"))
    deployment = execute(rpc, tx, (True, "0x" + code.hex()))
    base["to"] = deployment["contractAddress"]
    assert rpc.call("eth_getCode", base["to"], "latest") == "0x" + code.hex()
    paid = int(deployment["gasUsed"], 16)
    if meter:
        creation = intrinsic(init) + 32000 + 2*((len(init)+31)//32)
        assert meter["creationIntrinsic"] == creation
        assert creation + meter["creationFrame"] + 200*len(code) == meter["deployment"] == paid
    groups = {"init_bytes": [len(init)], "runtime_bytes": [len(code)],
              "deployment": [paid], "deployment.value": [int(failed["gasUsed"], 16)]}
    probes = {}
    for name, label, data, value in vectors(ids):
        expected = oracle(ids[name], data, value, METHODS[name])
        assert expected[0] == (label in {"ok", "trailing"})
        tx = dict(base, data="0x" + data.hex(), value=hex(value))
        used = int(execute(rpc, tx, expected)["gasUsed"], 16)
        group = name + "." + label
        if meter:
            frame = price(meter, name, data, value, expected[0])
            assert frame > 0 and used == intrinsic(data) + frame, (group, tx, used, frame)
            probes.setdefault(group, (tx, expected, used))
        groups.setdefault(group, []).append(used)
    # Separate from timed transactions so all variants use identical nonces.
    for args in probes.values():
        boundary(rpc, *args)
    return dict(creation_sha256=digest(init), runtime_sha256=digest(code), groups=groups)


def files(folder, source):
    creation, runtime = (hexfile(folder / f"{key}.hex") for key in ("creation", "runtime"))
    meter = json.loads((folder / "meter.json").read_text())
    abi = json.loads((folder / "abi.json").read_text())
    arg = {"type": "uint256", "name": ""}
    assert abi == [dict(type="function", name=key, inputs=[arg, arg], outputs=[arg],
                        stateMutability="pure") for key in METHODS]
    certificate = (folder / "Certificate.lean").read_text()
    check_source("PoolMath", certificate, source.read_bytes())
    for name, image in (("init", creation), ("rt", runtime)):
        assert f"def {name} : Bytes := {list(image)}\n" in certificate
    paths = [source, toolchain.HERE / "PoolMath.sol", toolchain.HERE / "PoolMath.lithe",
             *(folder / f for f in ("abi.json", "meter.json", "Certificate.lean"))]
    return (creation, runtime), meter, {p.name: digest(p.read_bytes()) for p in paths}


def benchmark(folder, source):
    tools = toolchain.activate()
    candidate, meter, hashes = files(folder, source)
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        signatures = [name + "(uint256,uint256)" for name in METHODS]
        ids = {s: rpc.keccak(s.encode())[2:10] for s in signatures}
        selectors = {name: bytes.fromhex(ids[s]) for name, s in zip(METHODS, signatures, strict=True)}
        assert set(meter["methods"]) == set(selectors) and len(set(selectors.values())) == 4
        routing = meter.get("routing")
        if routing:
            assert ("shift" in routing) != ("multiplier" in routing)
            assert routing["mask"] == 48 and len(routing["refusal"]) == 4
            if "invalid" in routing:
                assert routing["invalid"] == routing["refusal"][0]
                assert {route(routing, s) for k, s in selectors.items() if k != "average"} == {1, 2, 3}
            else:
                assert {route(routing, s) for s in selectors.values()} == set(range(4))
            assert "unknown" not in meter and "invalid" not in meter
        for name, selector in selectors.items():
            m = meter["methods"][name]
            assert m["selector"] == int.from_bytes(selector, "big")
            assert m["plain"] == (name == "average")
            assert (m["revertFrame"] == 0) == m["plain"]
            if routing and not m["plain"]:
                assert m["revertFrame"] == routing["refusal"][route(routing, selector)]
        variants = {candidate: ["candidate"]}
        for label, (init, code, methods) in toolchain.builds("PoolMath"):
            assert methods == ids
            variants.setdefault((bytes.fromhex(init), bytes.fromhex(code)), []).append(label)
        assert sum(map(len, variants.values())) == 18
        results = []
        for image, settings in variants.items():
            print(", ".join(settings), flush=True)
            with isolated(rpc):
                result = measure(rpc, *image, selectors, meter if image == candidate else None)
            results.append(dict(settings=settings, **result))
    return dict(tools=tools, fork="cancun", sha256=hashes, meter=meter, results=results)


def table(report):
    check_report(report)
    families = ["candidate", "solc", "solar", "lithe"]
    columns = {f: [r["groups"] for r in report["results"]
                   if f in {s.split("/")[0] for s in r["settings"]}] for f in families}
    first, = columns["candidate"]
    header = ["group", "count", "wins", "ties", "losses", *families, "max_delta"]
    rows = [header]
    for label, values in first.items():
        if label.endswith(".ok"):
            # Every method's first success is (7,3), with identical ABI costs.
            method = report["meter"]["methods"][label.split(".")[0]]
            fixed = intrinsic(method["selector"].to_bytes(4, "big") + word(7) + word(3))
            frames = [min(g[label][0] - fixed for g in columns[f]) for f in families]
            delta = frames[0] - min(frames[1:])
            rows.append([label[:-3]+".frame", 1, int(delta < 0), int(delta == 0),
                         int(delta > 0), *frames, delta])
        totals = [min(sum(group[label]) for group in columns[f]) for f in families]
        others = [g[label] for f in families[1:] for g in columns[f]]
        deltas = [n-min(rest) for n, *rest in zip(values, *others, strict=True)]
        rows.append([label, len(values), sum(d < 0 for d in deltas), deltas.count(0),
                     sum(d > 0 for d in deltas), *totals, max(deltas)])
    return "".join("\t".join(map(str, line)) + "\n" for line in rows)


def main():
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("folder", type=Path)
    cli.add_argument("--source", type=Path, default=toolchain.ROOT / "examples/libraries/PoolMath.hence")
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--write", type=Path)
    mode.add_argument("--check", type=Path)
    args = cli.parse_args()
    report = benchmark(args.folder, args.source)
    tsv = table(report)
    print(tsv, end="")
    for suffix, body in (("json", snapshot(report)), ("tsv", tsv)):
        name = "pool_math." + suffix
        if args.write:
            args.write.mkdir(parents=True, exist_ok=True)
            (args.write / name).write_text(body)
        if args.check and (args.check / name).read_text() != body:
            raise ValueError(f"Changed measurements from {args.check / name}")


if __name__ == "__main__":
    main()

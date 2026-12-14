"""Quota V1→V2 and V1→V2→V3, including real proxy creation and migrations.

Use existing local compilers and Anvil from bench/toolchain.py. The live run
also checks both Lean bundles. See Quota.md for scope and limitations.
"""
import argparse
from dataclasses import dataclass
from hashlib import sha256
import json
import subprocess
import sys

from run import MAX, chain, check_gas_schedule, hexfile, intrinsic, isolated, toolchain, word

ROOT, HERE = toolchain.ROOT, toolchain.HERE
BASE = ROOT / "FormalEVM/Upgrade"
WORK = ROOT / ".work/quota-bench"
OUT = HERE / "results"
ADMIN = "0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266"
FIRST = "0x5fbdb2315678afecb367f032d93f642f64180aa3"
SECOND = "0xe7f1725e7734ce288f8367e1bb143e90bb3f0512"
PROXY = "0x9fe46736679d2d9a65f0992f2272de9f3c7fa6e0"
ROLES = dict(first=FIRST, second=SECOND, proxy=PROXY)
ALICE = "0x70997970c51812dc3a010c7d01b50e0d17dc79c8"
BOB = "0x3c44cdddb6a900fa2b585dd299e03d12fa4293bc"
CAP = 10**24
POLICIES = ("spending", "reporting")
COMPILERS = ("candidate", "solc", "solar", "lithe")
METHODS = {
    "setLimit(address,uint256)": "36db43b5", "upgrade()": "d55ec697",
    "consume(uint256)": "483f31ab", "available(address)": "10098ad5",
    "rebase()": "af14052c", "spentMilli(address)": "c25cae36"}
ADVANCE = {"advance()": "ea105ac7"}
TABLE = OUT / "quota.tsv"
RAW = OUT / "quota-configs.json"
BODY = OUT / "quota-frames.tsv"


def hexword(n):
    return "0x" + word(n).hex()


def data(method, *args, lithe=False):
    selector = next(v for k, v in METHODS.items() if k.startswith(method+"("))
    if lithe and method == "upgrade":
        selector = ADVANCE["advance()"]
    return "0x" + selector + "".join(word(n).hex() for n in args)


def selectors(policy, role, lithe=False):
    start = 2 if role == "second" else 0
    end = 6 if policy == "reporting" and role != "first" else 4
    table = dict(list(METHODS.items())[start:end])
    if lithe and "upgrade()" in table:
        del table["upgrade()"]
        table.update(ADVANCE)
    return table


def candidate(policy):
    """The live check also binds these bytes to the instantiated Lean certificate."""
    second = "quota3" if policy == "reporting" else "quota2"
    pairs = [(hexfile(BASE / f"{stem}.init.hex"), hexfile(BASE / f"{stem}.runtime.hex"))
             for stem in ("quota", second)]
    proxy = bytes.fromhex(subprocess.check_output(
        [sys.executable, BASE / "build.py", "--link", FIRST, SECOND], text=True))
    return (*pairs, (proxy, proxy[25:]))


def required(pair):
    init, rt = pair
    # Deployment.base + Upgrade.Creation.Small.cost + code deposit, cold slots.
    size = (len(rt) + 31) // 32
    return (intrinsic(init) + 32_000 + 2*((len(init)+31)//32) + 25 + 2*22_100
            + 16 + 6*size + size*size//512 + 200*len(rt))


def certified(policy):
    images = candidate(policy)
    key = sha256(json.dumps(identities(images), sort_keys=True).encode()).hexdigest()[:20]
    dest = WORK / key / policy
    action = "verify" if dest.exists() else "build"
    subprocess.run([sys.executable, ROOT / "scripts/quota.py", action, "--policy", policy,
                    "--creator", ADMIN, "--first", FIRST, "--second", SECOND,
                    "--proxy", PROXY, "--out", dest], check=True, cwd=ROOT)
    manifest = json.loads((dest / "manifest.json").read_text())
    assert manifest["selectors"] == {k: "0x"+v for k, v in selectors(policy, "all").items()}
    for (role, addr), pair, deployment in zip(ROLES.items(), images, manifest["deployments"], strict=True):
        assert deployment == dict(role=role, destination=addr, gas=required(pair))
        for suffix, image in zip(("init", "runtime"), pair):
            assert hexfile(dest / f"{role}.{suffix}.hex") == image
    return images


@dataclass(frozen=True)
class Call:
    phase: int
    sender: str
    operation: str
    args: tuple
    name: str
    ok: bool
    result: str
    # None for a view or failure. Otherwise the exact SSTORE charge in the candidate.
    store: int | None
    slots: tuple

    @property
    def group(self):
        return "denied" if not self.ok else "read" if self.store is None else "write"


def scenario(policy):
    a, b = int(ALICE, 16), int(BOB, 16)
    phase, limits, spent = 1, {a: 0, b: 0}, {a: 0, b: 0}

    def step(name, sender, op, *args):
        nonlocal phase
        start, ok, result, store = phase, False, "0x", None
        if op == "setLimit":
            who, n = args
            if sender == ADMIN and phase == 1 and n <= CAP:
                ok = True
                store = 2100 + (100 if limits[who] == n else 2900 if limits[who] else 20000)
                limits[who] = n
        elif op == "upgrade":
            if sender == ADMIN and phase == 1:
                ok, store, phase = True, 2900, 2
        elif op == "rebase":
            if policy == "reporting" and sender == ADMIN and phase == 2:
                ok, store, phase = True, 2900, 3
        elif op == "consume":
            who, n = int(sender, 16), args[0]
            if phase >= 2 and spent[who] + n <= limits[who]:
                ok, store = True, 100 if n == 0 else 2900 if spent[who] else 20000
                spent[who] += n
        elif op == "available":
            ok, result = True, hexword(limits[args[0]] - spent[args[0]])
        elif op == "spentMilli":
            if phase == 3:
                ok, result = True, hexword(spent[args[0]] * 1000)
        else:
            raise ValueError(op)
        slots = (min(phase, 2), int(ADMIN, 16) + ((phase == 3) << 160),
                 limits[a], spent[a], limits[b], spent[b])
        return Call(start, sender, op, args, f"v{start}.{op}.{name}", ok, result, store, slots)

    yield step("initial", ALICE, "available", a)
    yield step("notAdmin", ALICE, "setLimit", a, 100)
    yield step("tooLarge", ADMIN, "setLimit", b, CAP+1)
    yield step("create", ADMIN, "setLimit", a, 100)
    yield step("replace", ADMIN, "setLimit", a, 99)
    yield step("same", ADMIN, "setLimit", a, 99)
    yield step("cap", ADMIN, "setLimit", b, CAP)
    yield step("configured", BOB, "available", a)
    yield step("early", ALICE, "consume", 1)
    yield step("early", ADMIN, "rebase")
    yield step("notAdmin", ALICE, "upgrade")
    yield step("freeze", ADMIN, "upgrade")
    yield step("frozen", ADMIN, "setLimit", a, 100)
    yield step("again", ADMIN, "upgrade")
    yield step("zero", ALICE, "consume", 0)
    yield step("first", ALICE, "consume", 9)
    yield step("overflow", ALICE, "consume", MAX)
    yield step("remaining", BOB, "available", a)
    yield step("tooLarge", ALICE, "consume", 91)
    yield step("early", BOB, "spentMilli", a)
    yield step("notAdmin", ALICE, "rebase")
    yield step("migrate", ADMIN, "rebase")
    if policy == "reporting":
        yield step("again", ADMIN, "rebase")
        yield step("prior", BOB, "spentMilli", a)
        yield step("prior", BOB, "available", a)
        yield step("frozen", ADMIN, "setLimit", a, 200)
    yield step("exhaust", ALICE, "consume", 90)
    yield step("after", ALICE, "consume", 1)
    yield step("all", BOB, "consume", CAP)
    yield step("empty", BOB, "available", a)
    yield step("alice", BOB, "spentMilli", a)
    yield step("bob", ALICE, "spentMilli", b)


def storage(rpc, lithe):
    keys = [0, 1]
    for addr in (ALICE, BOB):
        for base in (2, 3):
            if lithe:
                keys.append(int(rpc.keccak(word(int(addr, 16)) + word(base)), 16))
            else:
                keys.append(base + 2*int(addr, 16))

    def check(slots):
        commands = []
        for addr in (PROXY, FIRST, SECOND):
            wanted = slots if addr == PROXY else (1, int(ADMIN, 16), 0, 0, 0, 0)
            commands.extend(("eth_getStorageAt", [addr, hexword(k), "latest"], hexword(n))
                            for k, n in zip(keys, wanted, strict=True))
        rpc.check(commands, "proxy and implementation slots")
    return check


def tx(sender, calldata, target=PROXY, gas=500_000):
    base = {"from": sender, "gas": hex(gas), "data": calldata}
    return dict(base, to=target) if target else base


def deploy(rpc, images, is_candidate):
    out = {}
    for (role, addr), pair in zip(ROLES.items(), images, strict=True):
        init, rt = pair
        limit = required(pair) if is_candidate or role == "proxy" else 2_000_000
        message = tx(ADMIN, "0x" + init.hex(), None, limit)
        assert rpc.query(dict(message, value="0x1")) == (False, "0x")
        rc = rpc.send(message)
        assert rc["status"] == "0x1" and not rc["logs"] and rc["contractAddress"] == addr
        assert rpc.call("eth_getCode", addr, "latest") == "0x" + rt.hex()
        gas = int(rc["gasUsed"], 16)
        if is_candidate or role == "proxy":
            assert gas == limit, (role, gas, limit)
        out[role] = gas
    return out


def check_threshold(rpc, item, message):
    """Probe both sides of Upgrade.Proxy.threshold in the actual pre-state."""
    trace = rpc.call("debug_traceCall", message, "latest", {"tracer": "callTracer"})
    child, = trace["calls"]
    cost = int(child["gasUsed"], 16)
    payload = bytes.fromhex(message["data"][2:])
    size = (len(payload) + 31) // 32
    head = intrinsic(payload) + 4736 + 6*size
    need = cost + (max(2301-item.store, 0) if item.store is not None else 0)
    limit = head + max(need + (need-1)//63, cost + 20)
    assert rpc.query(dict(message, gas=hex(limit))) == (True, item.result), (item.name, limit)
    assert rpc.query(dict(message, gas=hex(limit-1))) == (False, "0x"), (item.name, limit)
    return limit


def invoke(rpc, item, lithe, is_candidate):
    calldata = data(item.operation, *item.args, lithe=lithe)
    message = tx(item.sender, calldata)
    expected = (item.ok, item.result)
    assert rpc.query(message) == expected, item
    limit = check_threshold(rpc, item, message) if is_candidate and item.ok else None
    receipt = rpc.send(message)
    assert receipt["status"] == hex(int(item.ok)) and not receipt["logs"]
    trace = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
    child, = trace["calls"]
    assert not child.get("calls") and child["type"] == "DELEGATECALL" and child["from"] == PROXY
    assert child["to"] == (FIRST if item.phase == 1 else SECOND) and child["input"] == calldata
    for call in (trace, child):
        assert call.get("output", "0x") == item.result
        assert call.get("error") == (None if item.ok else "execution reverted"), (item.name, call)
    gas, body = int(receipt["gasUsed"], 16), int(child["gasUsed"], 16)
    raw = bytes.fromhex(calldata[2:])
    assert gas == intrinsic(raw) + 4736 + 6*((len(raw)+31)//32) + body + (20 if item.ok else 21)
    return gas, limit


def checks(rpc, item, lithe, tested):
    """Non-metered probes only. Each uses the same state as the successful tx."""
    calldata = data(item.operation, *item.args, lithe=lithe)
    helper = "0x365f5f375f5f365f73" + PROXY[2:] + "620186a0fa5000"
    # One-call code override at the intended sender. This keeps the admin
    # identity inside a real STATICCALL and changes no state on the node.
    trace = rpc.call("debug_traceCall", tx(ADMIN if item.sender != ADMIN else ALICE,
                                            calldata, item.sender), "latest",
                     {"tracer": "callTracer", "stateOverrides": {item.sender: {"code": helper}}})
    proxy, = trace["calls"]
    child, = proxy["calls"]
    assert proxy["type"] == "STATICCALL" and proxy["to"] == PROXY
    assert child["type"] == "DELEGATECALL" and child["to"] == (FIRST if item.phase == 1 else SECOND)
    if item.store is None:
        assert proxy["output"] == item.result and child["output"] == item.result
    else:
        assert proxy["error"] == "execution reverted" and proxy.get("output", "0x") == "0x"
        assert child["error"] == "StateChangeDuringStaticCall"

    if (item.phase, item.operation) in tested:
        return
    tested.add((item.phase, item.operation))
    message = tx(item.sender, calldata)
    assert rpc.query(dict(message, data=calldata+"ff00")) == (True, item.result)
    malformed = [dict(message, value="0x1")]
    malformed += [dict(message, data=calldata[:end]) for end in range(2, len(calldata), 2)]
    malformed += [dict(message, data="0x00000000"+calldata[10:])]
    if item.operation in ("setLimit", "available", "spentMilli"):
        malformed += [dict(message, data=calldata[:10]+word(item.args[0] | (1 << 160)).hex()+calldata[74:])]
    queries = [dict(id=i, jsonrpc="2.0", method="eth_call", params=[m, "latest"])
               for i, m in enumerate(malformed)]
    results = sorted(rpc.request(queries), key=lambda r: r["id"])
    for i, (m, result) in enumerate(zip(malformed, results, strict=True)):
        err = result.get("error", {})
        assert result["id"] == i and err.get("code") == 3 and err.get("data") == "0x", (m, result)


def variants(original, policy, compilers):
    yield "candidate", original
    for setting, (init, code, ids) in compilers["First"].items():
        lithe = setting.startswith("lithe/")
        partner = "Reporting" if policy == "reporting" else "Second"
        mint, rt, other = compilers[partner][setting]
        assert ids == selectors(policy, "first", lithe)
        assert other == selectors(policy, "second", lithe)
        yield setting, ((bytes.fromhex(init), bytes.fromhex(code)),
                        (bytes.fromhex(mint), bytes.fromhex(rt)), original[-1])


def identities(images):
    return {role: {"init_bytes": len(init), "runtime_bytes": len(rt),
                   "init_sha256": sha256(init).hexdigest(), "runtime_sha256": sha256(rt).hexdigest()}
            for role, (init, rt) in zip(ROLES, images, strict=True)}


def measure(rpc, policy, original, compilers):
    grouped = {}
    for setting, images in variants(original, policy, compilers):
        grouped.setdefault(images, []).append(setting)
    results = []
    for images, settings in grouped.items():
        with isolated(rpc):
            is_candidate, lithe = "candidate" in settings, "lithe/prague" in settings
            fees = deploy(rpc, images, is_candidate)
            verify = storage(rpc, lithe)
            verify((1, int(ADMIN, 16), 0, 0, 0, 0))
            calls, limits, tested = {}, {}, set()
            for item in scenario(policy):
                if item.ok:
                    checks(rpc, item, lithe, tested)
                calls[item.name], cap = invoke(rpc, item, lithe, is_candidate)
                if cap is not None:
                    limits[item.name] = cap
                verify(item.slots)
            print(policy, settings, "deploy", sum(fees.values()), "calls", sum(calls.values()), flush=True)
            results.append(dict(settings=settings, images=identities(images), deploy=fees,
                                calls=calls, candidate_minimum_gas=limits))
    return results


def inputs():
    sources = [path for ext in ("sol", "lithe") for path in HERE.glob("Quota*."+ext)]
    sources += [HERE/"toolchain.py", HERE/"quota.py"]
    return dict(tools={key: v[0] for key, v in toolchain.TOOLS.items()}, fork="Cancun",
                sha256={src.name: sha256(src.read_bytes()).hexdigest() for src in sources})


def benchmark():
    toolchain.activate()
    packages = {policy: certified(policy) for policy in POLICIES}
    compilers = {suffix: dict(toolchain.builds("Quota"+suffix)) for suffix in ("First","Second","Reporting")}
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        assert rpc.call("eth_accounts")[:3] == [ADMIN, ALICE, BOB]
        for sig, selector in {**METHODS, **ADVANCE}.items():
            assert rpc.keccak(sig.encode())[2:10] == selector
        return dict(inputs=inputs(), policies={name: measure(rpc, name, images, compilers)
                                              for name, images in packages.items()})


def metrics(row, cases):
    for kind in ("init_bytes", "runtime_bytes"):
        yield (kind, "total"), sum(x[kind] for x in row["images"].values())
    for role in ROLES:
        yield ("deploy", role), row["deploy"][role]
    gas = row["calls"]
    deployment = sum(row["deploy"].values())
    yield ("deploy", "total"), deployment
    for group in ("write", "read", "denied"):
        yield (group, "total"), sum(gas[case.name] for case in cases if case.group == group)
    yield ("success", "total"), sum(gas[case.name] for case in cases if case.ok)
    yield ("all", "deploy+transactions"), deployment + sum(gas.values())
    for case in cases:
        yield (case.group, case.name), gas[case.name]


def check(policy, rows):
    original = candidate(policy)
    cases = list(scenario(policy))
    assert rows[0]["settings"] == ["candidate"]
    assert rows[0]["images"] == identities(original)
    assert rows[0]["deploy"] == {key: required(img) for key, img in zip(ROLES, original)}
    settings = ["candidate", "lithe/prague"] + [
        f"{mode}/{n}" for mode in ("solc/legacy", "solc/viaIR", "solar/gas", "solar/size")
        for n in (1, 200, 10000, 1000000)]
    assert sorted(k for row in rows for k in row["settings"]) == sorted(settings)
    for i, row in enumerate(rows):
        assert row["settings"] and len({k.split("/")[0] for k in row["settings"]}) == 1
        assert row["images"]["proxy"] == rows[0]["images"]["proxy"]
        assert row["deploy"]["proxy"] == rows[0]["deploy"]["proxy"]
        assert row["deploy"].keys() == row["images"].keys() == ROLES.keys()
        assert set(row["calls"]) == {case.name for case in cases}
        assert set(row["candidate_minimum_gas"]) == {case.name for case in cases if case.ok and i == 0}
        for case in cases:
            limit = row["candidate_minimum_gas"].get(case.name)
            gas = row["calls"][case.name]
            assert 21000 < gas <= 500_000
            if limit is not None:
                payload = bytes.fromhex(data(case.operation, *case.args)[2:])
                head = intrinsic(payload) + 4736 + 6*((len(payload)+31)//32)
                cost = gas - head - 20
                need = cost + (max(2301-case.store, 0) if case.store is not None else 0)
                assert cost > 0 and limit == head + max(need + (need-1)//63, cost + 20)
    return cases


def report(snapshot):
    assert snapshot["inputs"] == inputs() and set(snapshot["policies"]) == set(POLICIES)
    lines = [["policy", "kind", "operation", *COMPILERS, "candidate_minus_best"]]
    frames = [["policy", "operation", "candidate_tx", "candidate_minimum_gas",
               *[family + "_delegate" for family in COMPILERS]]]
    for policy, rows in snapshot["policies"].items():
        cases = check(policy, rows)
        stats = [(row["settings"][0].split("/")[0], dict(metrics(row, cases))) for row in rows]
        for key in stats[0][1]:
            values = [min(ms[key] for who, ms in stats if who == family) for family in COMPILERS]
            lines.append([policy, *key, *values, values[0] - min(values[1:])])
        for case in cases:
            if not case.ok:
                continue
            calldata = bytes.fromhex(data(case.operation, *case.args)[2:])
            # The Lithe alias for upgrade() has the same intrinsic cost.
            assert intrinsic(calldata) == intrinsic(bytes.fromhex(data(case.operation, *case.args, lithe=True)[2:]))
            overhead = intrinsic(calldata) + 4736 + 6*((len(calldata)+31)//32) + 20
            bodies = [min(ms[case.group, case.name] - overhead for who, ms in stats if who == family)
                      for family in COMPILERS]
            frames.append([policy, case.name, rows[0]["calls"][case.name],
                           rows[0]["candidate_minimum_gas"][case.name], *bodies])

    def tsv(records):
        return "".join("\t".join(map(str, row)) + "\n" for row in records).encode()

    return tsv(lines), tsv(frames)


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--offline", action="store_true", help="numerical audit of existing tables")
    modes.add_argument("--write", action="store_true", help="replace tables after a live run")
    args = parser.parse_args()
    source = json.loads(RAW.read_bytes()) if args.offline else benchmark()
    raw = (json.dumps(source, indent=2, sort_keys=True)+"\n").encode()
    table, frames = report(json.loads(raw))
    if args.write:
        RAW.write_bytes(raw)
        TABLE.write_bytes(table)
        BODY.write_bytes(frames)
    elif raw != RAW.read_bytes() or table != TABLE.read_bytes() or frames != BODY.read_bytes():
        raise SystemExit("Quota results differ from the checked-in snapshot.")
    print(table.decode(), end="")


if __name__ == "__main__":
    main()

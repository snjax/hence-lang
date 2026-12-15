"""Measure the Fixed Collection and matching ERC-20 consumers on Cancun."""
import argparse
from dataclasses import dataclass
from typing import Callable
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from auto_compare import ROOT, digest
from count_cache import COMPILERS, deploy
from fixed_profile import RESULTS, SOURCES, canonical, package, static_observation
from run import MAX, chain, check_gas_schedule, execute, hexfile, isolated, toolchain
from scenario import word
from static_forward import create

sys.path.insert(0, str(ROOT / "scripts"))
from fixed_token_fixture import TRUE, TokenFixture, check_call, encode
from test_fixed_collection import callback, relay


@dataclass(frozen=True)
class Profile:
    name: str
    write: str
    views: tuple[str, ...]
    callback: Callable
    cumulative: bool = False

    @property
    def abi(self):
        return {**{k+"()": ("view", ["uint256"]) for k in self.views}, self.write+"(uint256)": ("nonpayable", [])}

    def update(self, old, amount):
        return old + amount if self.cumulative else amount


COLLECTION = Profile("Collection", "collect", ("stored", "balance"), callback)


def surface(abi, profile):
    ctor, = (x for x in abi if x["type"] == "constructor")
    assert ctor["stateMutability"] == "nonpayable" and [p["type"] for p in ctor["inputs"]] == ["address"]
    assert not ctor.get("outputs")
    expected = [("function", name, (), ("uint256",), "view", None) for name in profile.views]
    expected.append(("function", profile.write, (("uint256", None),), (), "nonpayable", None))
    assert canonical([x for x in abi if x != ctor]) == sorted(expected)


def images(fixture, profile):
    expected = {s: fixture.tags[s.split("(")[0]][2:] for s in profile.abi}
    builds = {(fixture.init, fixture.runtime): ["fixed"]}
    for label, (init, rt, ids) in toolchain.builds(profile.name, SOURCES, check_abi=lambda abi: surface(abi, profile)):
        assert ids == expected, ids
        builds.setdefault((bytes.fromhex(init), bytes.fromhex(rt)), []).append(label)
    assert len({s for labels in builds.values() for s in labels}) == 18
    return builds


def guard(trace, method, ok, profile):
    ops = [step for step in trace["structLogs"] if step["depth"] == 1 and
           step["op"] in ("TLOAD", "TSTORE", "CALL", "STATICCALL", "SSTORE")]
    sequence = [step["op"] for step in ops]
    if method == profile.write:
        assert sequence == ["TLOAD", "TSTORE", "CALL"] + (["SSTORE", "TSTORE"] if ok else []), sequence
        key = ops[0]["stack"][-1]
        assert ops[1]["stack"][-1] == key and int(ops[1]["stack"][-2], 16) == 1
        if ok:
            assert ops[-1]["stack"][-1] == key and int(ops[-1]["stack"][-2], 16) == 0
    elif method == "balance":
        assert sequence == ["TLOAD", "STATICCALL"], sequence
    elif method == profile.views[0]:
        assert sequence == ["TLOAD"], sequence
    else:
        assert sequence in ([], ["TLOAD"]), sequence
    return sum(step["gasCost"] for step in ops if step["op"].startswith("T"))


def measure(f, init, runtime, profile):
    read, write = profile.views[0], profile.write
    rpc, tags, token = f.rpc, f.tags, f.token
    user, helper = rpc.call("eth_accounts")[1:3]
    base = {**f.base, "from": user}
    arg = bytes.fromhex(word(token))
    client, paid = deploy(rpc, f.base, init+arg, runtime)
    info = dict(client=client, deploy=paid)
    gas, transient, cases = {}, {}, {}

    # Probe the init-data length separately. Some decoders accept extra bytes.
    extra = rpc.query(dict(f.base, data="0x"+(init+arg+b"\xff").hex()))
    assert extra in ((True, "0x"+runtime.hex()), (False, "0x"))
    info["accepts_extra_constructor_byte"] = extra[0]
    for key, data, value in (("value", arg, 1), ("dirty", b"\x01"+arg[1:], 0), ("short", arg[:-1], 0)):
        tx = dict(f.base, data="0x"+(init+data).hex(), value=hex(value))
        gas["deploy."+key] = int(execute(rpc, tx, (False, "0x"))["gasUsed"], 16)

    def state(target, peer, last):
        rpc.check([("eth_getStorageAt", [target, "0x0", "latest"], "0x"+word(peer)),
                   ("eth_getStorageAt", [target, "0x1", "latest"], "0x"+word(last)),
                   ("eth_getBalance", [target, "latest"], "0x0"),
                   ("eth_call", [dict(to=target, data=tags[read]), "latest"], "0x"+word(last))], "client")

    def balances(owner, left, allowance, held, last):
        state(client, token, last)
        rpc.check([("eth_call", [dict(to=token, data=tags[k]+encode(args)), "latest"], "0x"+word(n))
                   for k, args, n in (("balanceOf", (owner,), left), ("balanceOf", (client,), held),
                                      ("allowance", (owner, client), allowance))] +
                  [("eth_call", [dict(to=client, data=tags[k]), "latest"], "0x"+word(held))
                   for k in profile.views[1:]], "token")

    def record(key, target, method, data, *, value=0, ok=True, output="0x", logs=(), **expected):
        tx = dict(base, to=target, data=data, value=hex(value))
        assert key not in cases
        cases[key] = dict(target=target, method=method, data=data, value=value,
                          ok=ok, output=output, **expected)
        if method == profile.write:
            # The first TSTORE must fail under static entry without calling the token.
            static_observation(rpc, tx, helper, dict(mode="update", status=True, output="0x"), "guarded")
        assert rpc.query(tx) == (ok, output), (key, tx)
        trace = rpc.call("debug_traceCall", tx, "latest", {"disableStorage": True, "disableMemory": True})
        assert trace["failed"] != ok
        transient[key] = guard(trace, method, ok, profile)
        receipt = rpc.send(tx)
        assert (receipt["status"], chain.logs(receipt)) == (hex(int(ok)), list(logs)), (key, receipt)
        gas[key] = int(receipt["gasUsed"], 16)
        top = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
        assert top.get("output", "0x") == output and top.get("error") == (None if ok else "execution reverted")
        return top.get("calls", [])

    f.fund(user, 100)
    held = last = allowed = 0
    balances(user, 100, allowed, held, last)

    def views(label):
        assert not record(read+"."+label, client, read, tags[read], output="0x"+word(last))
        if "balance" in profile.views:
            child, = record("balance."+label, client, "balance", tags["balance"], output="0x"+word(held))
            assert not check_call(child, "STATICCALL", client, token, tags["balanceOf"]+word(client), "0x"+word(held))
        balances(user, 100-held, allowed, held, last)

    # Exhaust every short prefix outside the timed history. Even with no
    # allowance, an accidentally decoded zero amount could otherwise succeed.
    data = tags[write] + word(1)
    rpc.check([("eth_call", [dict(base, to=client, data=tags[k]+"ff"), "latest"], "0x"+word(0))
               for k in profile.views], "tailed reads")
    for length in range(36):
        assert rpc.query(dict(base, to=client, data=data[:2+2*length])) == (False, "0x")
    views("empty")
    for key, approval, n in (("denied", None, 1), ("zero", 70, 0), ("first", None, 13),
                             ("same", None, 13), ("rewrite", None, 11), ("allowance", None, 34),
                             ("insufficient", MAX, 64), ("unlimited", None, 7),
                             ("zeroAgain" if profile.cumulative else "clear", None, 0)):
        if approval is not None:
            allowed = approval
            f.approve(user, client, allowed)
        error = None
        if n > allowed:
            error = tags["ERC20InsufficientAllowance"]+encode((client, allowed, n))
        elif n > 100-held:
            error = tags["ERC20InsufficientBalance"]+encode((user, 100-held, n))
        else:
            held += n
            last = profile.update(last, n)
            if allowed != MAX:
                allowed -= n
        payload = tags[write]+word(n)+("cafe" if key == "rewrite" else "")
        logs = [] if error else [f.event("Transfer", user, client, n)]
        child, = record(write+"."+key, client, write, payload, ok=not error, logs=logs, approval=approval,
                        last=last, held=held, allowance=allowed, reply=error or TRUE)
        assert not check_call(child, "CALL", client, token, tags["transferFrom"]+encode((user, client, n)),
                              error or TRUE, not error)
        balances(user, 100-held, allowed, held, last)
        if key == "first":
            views("hit")
    for method in (write, *profile.views):
        payload = tags[method] + (word(9) if method == write else "")
        assert not record(method+".value", client, None, payload, value=1, ok=False)
        assert not record(method+".short", client, None, payload[:-2], ok=False)
    for key, payload in [("unknown", "0xffffffff"), ("empty", "0x")]:
        assert not record(key, client, None, payload, ok=False)
    balances(user, 100-held, allowed, held, last)

    # Separate, unscored double call. The first payment must release the lock,
    # but a failed second payment must roll back the approval and both transfers.
    router = create(rpc, f.deployer, relay(token, client, dict(tags, collect=tags[write])))
    f.fund(router, 20)
    for n, ok in [(16, False), (6, True)]:
        events = [f.event("Approval", router, client, 20), f.event("Transfer", router, client, 5),
                  f.event("Transfer", router, client, n)]
        approval, a, b = f.send(user, router, "0x"+encode((5, n)), ok=ok, logs=events if ok else [])
        assert not check_call(approval, "CALL", router, token, tags["approve"]+encode((client, 20)), TRUE)
        for frame, amount, success in ((a, 5, True), (b, n, ok)):
            child, = check_call(frame, "CALL", router, client, tags[write]+word(amount), ok=success)
            reply = TRUE if success else tags["ERC20InsufficientAllowance"]+encode((client, 15, n))
            assert not check_call(child, "CALL", client, token, tags["transferFrom"]+encode((router, client, amount)),
                                  reply, success)
        if ok:
            balances(router, 9, 9, held+11, profile.update(profile.update(last, 5), n))
        else:
            balances(router, 20, 0, held, last)

    peer = create(rpc, f.deployer, profile.callback(tags))
    probe, _ = deploy(rpc, f.base, init+bytes.fromhex(word(peer)), runtime)
    info.update(probe=probe, callback=peer)
    last = peer_last = 0
    modes = [("one", 1, 32), ("zero", 0, 32), ("two", 2, 32), ("wide", 257, 32), ("max", MAX, 32),
             ("empty", 1, 0), ("short", 256, 31), ("extra", 1, 33), ("long", 1, 64), ("revert", 1, 32)]
    requests = [(key, value, size, n) for n, (key, value, size) in enumerate(modes, 40)]
    if profile.cumulative:
        # Only the first payment (40) succeeded. Cross the uint256 boundary
        # with a cooperating peer, which can acknowledge more than ERC-20 supply.
        requests += [("toMax", 1, 32, MAX-40), ("overflow", 1, 32, 1), ("maxPlusZero", 1, 32, 0)]
    for key, value, size, n in requests:
        reverted = key == "revert"
        setup = "0x"+encode((value, size, reverted))
        execute(rpc, dict(f.base, to=peer, data=setup), (True, "0x"))
        result = "0x"+encode((value, 0))[:2*size]
        ok = not reverted and result == TRUE and profile.update(last, n) <= MAX
        log = dict(address=peer, topics=["0x"+word(0), "0x"+word(n)], data="0x")
        child, = record("callback."+key, probe, write, tags[write]+word(n), ok=ok,
                        logs=[log] if ok else [], setup=setup, reply=result)
        frames = check_call(child, "CALL", probe, peer, tags["transferFrom"]+encode((user, probe, n)),
                            result, not reverted)
        attempts = [("STATICCALL", tags[k]) for k in profile.views] + [("CALL", tags[write]+word(987))]
        for frame, (kind, payload) in zip(frames, attempts, strict=True):
            assert not check_call(frame, kind, peer, probe, payload, ok=False)
        if ok:
            last = profile.update(last, n)
            peer_last = n
        assert rpc.call("eth_getStorageAt", peer, "0x3", "latest") == "0x"+word(peer_last)
        state(probe, peer, last)
        if "balance" in profile.views and key in ("one", "empty", "short", "extra", "long", "revert"):
            # Without an active writer a nested read must observe the last committed value.
            result = "0x"+encode((last, 0))[:2*size]
            ok = not reverted and size == 32
            child, = record("nested."+key, probe, "balance", tags["balance"], ok=ok,
                            output=result if ok else "0x", reply=result)
            nested, = check_call(child, "STATICCALL", probe, peer, tags["balanceOf"]+word(probe),
                                 result, not reverted)
            assert not check_call(nested, "STATICCALL", peer, probe, tags[read], "0x"+word(last))
    return dict(**info, gas=gas, transient=transient), cases


def compare(rpc, path, profile):
    f = TokenFixture(rpc, path, profile.abi)
    rows = []
    for (init, runtime), labels in images(f, profile).items():
        print(" ".join(labels), flush=True)
        with isolated(rpc):
            row, cases = measure(f, init, runtime, profile)
        if not rows:
            history = cases
        else:
            assert cases == history and all(row[k] == rows[0][k] for k in ("client", "callback", "probe"))
        rows.append(dict(labels=labels, init_bytes=len(init), runtime_bytes=len(runtime),
                         init_sha256=digest(init), runtime_sha256=digest(runtime), **row))
    return dict(users=rpc.call("eth_accounts")[:3], tags=f.tags, cases=history, peer=f.token,
                peer_sha256={k: digest(hexfile(ROOT / f"backend/token.{k}.hex")) for k in ["creation", "runtime"]},
                mock_runtime_sha256=digest(profile.callback(f.tags)), measurements=rows,
                references={ext: digest((SOURCES / (profile.name+"."+ext)).read_bytes()) for ext in ("sol", "lithe")})


def tables(report, methods):
    data = report["measurements"]
    groups = {kind: [(s, row) for row in data for s in row["labels"] if s.split("/")[0] == kind]
              for kind in COMPILERS}
    cases = report["cases"]
    real = {k: c for k, c in cases.items() if c["target"] == data[0]["client"]}
    summary = ["\t".join(["setting", "runtime_B", "deploy", *methods, "reverts", "total", "fixed_minus_setting"])]

    def score(row):
        return row["deploy"] + sum(row["gas"][name] for name in real)

    for group in groups.values():
        label, best = min(group, key=lambda x: (score(x[1]), x[1]["runtime_bytes"], x[0]))
        success = [sum(best["gas"][name] for name, c in real.items() if c["ok"] and c["method"] == op)
                   for op in methods]
        failures = score(best) - best["deploy"] - sum(success)
        summary.append("\t".join(map(str, [label, best["runtime_bytes"], best["deploy"], *success, failures,
                                           score(best), score(data[0])-score(best)])))
    calls = ["transaction\toutcome\tfixed\tsolc\tsolar\tlithe\tfixed_minus_best\tfixed_lock_gas"]
    for key in ["deploy", *data[0]["gas"]]:
        ok = key == "deploy" or key in cases and cases[key]["ok"]
        fees = [min(row["deploy"] if key == "deploy" else row["gas"][key] for _, row in group)
                for group in groups.values()]
        calls.append("\t".join(map(str, [key, "success" if ok else "revert", *fees, fees[0]-min(fees[1:]),
                                         data[0]["transient"].get(key, 0)])))
    return "\n".join(summary)+"\n", "\n".join(calls)+"\n"


def suite(contract, methods, check_surface, run_cases, *, directory=None):
    parser = argparse.ArgumentParser(description=f"Measure Fixed {contract} and matching ERC-20 consumers on Cancun")
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--write", action="store_true")
    modes.add_argument("--check", action="store_true")
    parser.add_argument("--package", type=Path, help=f"verify an existing {contract} package instead of building")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    tools = toolchain.activate()
    with TemporaryDirectory() as tmp:
        path = args.package.resolve() if args.package else Path(tmp) / contract
        source, native, abi, init, rt = package(contract, path, bool(args.package), "fixed")
        check_surface(abi)
        with chain.anvil() as rpc:
            check_gas_schedule(rpc)
            report = dict(tools=tools, hardfork="Cancun", source_sha256=source,
                          native_decide_facts=native, assumptions=json.loads((path / "assumptions.json").read_bytes()),
                          **run_cases(rpc, path))
        assert report["measurements"][0]["runtime_sha256"] == digest(rt)
        assert report["measurements"][0]["init_sha256"] == digest(init)
    summary, calls = tables(report, methods)
    print(summary+calls, end="")
    for name, text in [("measurements.json", json.dumps(report, indent=2)+"\n"),
                       ("summary.tsv", summary), ("calls.tsv", calls)]:
        path = RESULTS / (directory or contract.lower()) / name
        if args.write:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        elif path.read_text() != text:
            raise SystemExit(f"measurement differs from {path}")


def main(profile=COLLECTION):
    suite(profile.name, (profile.write, *profile.views), lambda abi: surface(abi, profile),
          lambda rpc, path: compare(rpc, path, profile))


if __name__ == "__main__":
    main()

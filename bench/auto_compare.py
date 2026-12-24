"""Replay scalar certificates, then compare exact transaction histories on Cancun Anvil."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from inventory import raw, static
from run import MAX, chain, check_gas_schedule, execute, hexfile, isolated, toolchain, word

ROOT = toolchain.ROOT
OUTPUT = ROOT / "bench/results/auto.json"
LIMIT = 10000
METHODS = {"Allocation": {"allocate": (2, False), "available": (0, True)},
           "Reserve": {"available": (0, True), "book": (1, True), "cancel": (1, False)}}
START = {"Allocation": dict(free=LIMIT, reserved=0, fees=0), "Reserve": dict(held=0)}


def source(name):
    return ROOT / f"examples/auto/{name}.hence"


def package(name, folder, verify):
    """Always run the certificate checker for the exact source and images used here."""
    path = folder / name
    subprocess.run([sys.executable, ROOT / "scripts/hence_alpha.py", "verify" if verify else "build",
                    source(name), path, "--engine", "auto"], check=True)
    uint = [{"name": "", "type": "uint256"}]
    expected = [dict(type="function", name=m, inputs=count*uint, outputs=uint if returns else [],
                     stateMutability="view" if m == "available" else "nonpayable")
                for m, (count, returns) in METHODS[name].items()]
    assert json.loads((path / "abi.json").read_bytes()) == expected
    plan = json.loads((path / "plan.json").read_bytes())
    slots, derived = plan["slots"], plan["derived"]
    assert slots.keys().isdisjoint(derived) and slots.keys() | derived.keys() == START[name].keys()
    return slots, derived, (hexfile(path / "creation.hex"), hexfile(path / "runtime.hex"))


def decode(tree, stored):
    match tree:
        case ["lit", n]:
            return n
        case ["scalar", name]:
            return stored[name]
        case ["add", a, b]:
            return decode(a, stored) + decode(b, stored)
        case ["mul", a, b]:
            return decode(a, stored) * decode(b, stored)
        case ["div", a, b]:
            return decode(a, stored) // decode(b, stored)
        case ["sub", a, b]:
            return max(0, decode(a, stored) - decode(b, stored))
        case _:
            raise ValueError(f"unsupported derived field {tree}")


def scalar_abi(methods, views, errors=()):
    """Names of arguments are not on the wire. Check all types and mutability."""
    def uint(n):
        return ("uint256",) * n

    expected = [("function", m, uint(n), uint(returns), "view" if m in views else "nonpayable")
                for m, (n, returns) in methods.items()]
    expected += [("error", m, uint(n), (), "") for m, n in errors]

    def check(abi):
        signatures = []
        constructors = 0
        for item in abi:
            args = tuple(x["type"] for x in item["inputs"])
            returns = tuple(x["type"] for x in item.get("outputs", []))
            if item["type"] == "constructor":
                constructors += 1
                assert constructors == 1 and not args and not returns and item["stateMutability"] == "nonpayable"
            else:
                signatures.append((item["type"], item["name"], args, returns, item.get("stateMutability", "")))
        if sorted(signatures) != sorted(expected):
            raise ValueError(f"scalar ABI mismatch {signatures} vs {expected}")
    return check


def references(name, reduced, check_abi):
    if not reduced:
        yield from toolchain.builds(name, check_abi=check_abi)
        return
    # Let every compiler compete on both hand-written layouts. Fees are
    # unobservable except through the invariant and the available balance.
    assert name == "Allocation"
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        for ext, declaration, effect in (
            ("sol", "    uint256 private fees;", "            fees += fee;"),
            ("lithe", " fees : uint;", "  storage.fees := Uint.wrappingAdd(storage.fees, fee);"),
        ):
            path = toolchain.HERE / f"{name}.{ext}"
            content = path.read_text()
            assert content.count(declaration) == content.count(effect) == 1
            (folder / path.name).write_text(content.replace(declaration, "").replace(effect, ""))
        yield from toolchain.builds(name, folder, check_abi=check_abi)


def images(rpc, name, *, methods=None, initial=None):
    methods = METHODS[name] if methods is None else methods
    initial = START[name] if initial is None else initial
    tags = {}
    for method, (n, _) in methods.items():
        signature = method + "(" + ",".join(["uint256"] * n) + ")"
        tags[signature] = rpc.keccak(signature.encode())[2:10]
    tags_by_name = {k.split("(")[0]: bytes.fromhex(v) for k, v in tags.items()}
    errors = (("Invalid", 1), ("Closed", 0)) if name == "Redemption" else ()
    check_abi = scalar_abi(methods, {"available"}, errors)
    variants = []
    for reduced in ([False, True] if name == "Allocation" else [False]):
        group = {}
        for label, (init, rt, actual) in references(name, reduced, check_abi):
            assert actual == tags, (name, label, actual, tags)
            image = bytes.fromhex(init), bytes.fromhex(rt)
            group.setdefault(image, []).append(("derived/" if reduced else "") + label)
        slots = {key: i for i, key in enumerate(initial)}
        decoder = {}
        if reduced:
            slots.pop("fees")
            decoder["fees"] = ["sub", ["lit", LIMIT], ["add", ["scalar", "free"], ["scalar", "reserved"]]]
        variants.extend((slots, decoder, code, labels) for code, labels in group.items())
    return tags_by_name, variants


def available(state):
    if "remaining" in state:
        return state["remaining"]
    return LIMIT - state["held"] if "held" in state else state["free"]


def transition(state, method, args):
    """A Python integer model, independent of the scheduler and the emitted plan."""
    if method == "available":
        return state, raw(available(state))
    amount = args[0]
    if method == "allocate":
        fee = args[1]
        if amount + fee <= state["free"]:
            new = dict(free=state["free"] - amount - fee, reserved=state["reserved"] + amount)
            new["fees"] = LIMIT - new["free"] - new["reserved"]
            assert new["fees"] == state["fees"] + fee
            return new, "0x"
    elif method == "book":
        if amount <= available(state):
            held = state["held"] + amount
            return dict(held=held), raw(held)
    elif method == "cancel":
        if amount <= state["held"]:
            return dict(held=state["held"] - amount), "0x"
    else:
        raise ValueError(method)
    return state, None


def scenario(name, tags):
    state = START[name]
    cases = {}

    def add(key, data, value=0, call=None):
        nonlocal state
        returned = None
        mode = "revert"
        if call is not None:
            method, args = call
            state, returned = transition(state, method, args)
            if method == "available":
                mode = "return"
            elif returned is not None or method == "cancel":
                # The implicit debit raises a static exception even on overdraw.
                mode = "staticViolation"
        assert key not in cases
        cases[key] = dict(input="0x"+data.hex(), value=value, status=returned is not None,
                          output=returned or "0x", static=mode if not value else None, state=state)

    def invoke(key, method, *args, tail=b""):
        assert len(args) == METHODS[name][method][0]
        add(key, tags[method]+b"".join(map(word, args))+tail, call=(method, args))

    invoke("initial", "available")
    if name == "Allocation":
        invoke("first", "allocate", 1200, 30)
        invoke("again", "allocate", 700, 3)
        invoke("zero", "allocate", 0, 0)
        invoke("feeOnly", "allocate", 0, 1, tail=b"\xff\x00")
        invoke("maxAmount", "allocate", MAX, 1)
        invoke("maxFee", "allocate", 1, MAX)
        invoke("excessFee", "allocate", state["free"], 1)
        invoke("all", "allocate", state["free"] - 1, 1)
        invoke("empty", "allocate", 1, 0)
    else:
        invoke("first", "book", 1200)
        invoke("again", "book", 700)
        invoke("zero", "book", 0)
        invoke("maxAmount", "book", MAX)
        invoke("excessCancel", "cancel", state["held"] + 1)
        invoke("partial", "cancel", 100, tail=b"\x00\xfe")
        invoke("all", "book", available(state))
        invoke("full", "book", 1)
        invoke("clear", "cancel", LIMIT)
        invoke("empty", "cancel", MAX)
    invoke("final", "available", tail=b"\xde\xad")
    for method, tag in tags.items():
        data = tag + word(0)*METHODS[name][method][0]
        add(f"{method}.short", data[:-1])
        add(f"{method}.value", data, 1)
        add(f"{method}.unknown", bytes([tag[0]]) + tag[1:3] + bytes([tag[3] ^ 1]) + data[4:])
    add("noSelector", b"")
    return cases


def measure(rpc, init, rt, layout, derived, state, tags, cases, *, views=None, unpack=None):
    users = rpc.call("eth_accounts")
    base = {"from": users[0], "gas": hex(2_000_000)}
    launch = dict(base, data="0x"+init.hex())
    failed = execute(rpc, dict(launch, value="0x1"), (False, "0x"))
    deployed = execute(rpc, launch, (True, "0x"+rt.hex()))
    address = deployed["contractAddress"]
    assert rpc.call("eth_getCode", address, "latest") == "0x"+rt.hex()

    def check(values):
        if layout is None:
            # A Core package proves its own layout. Compare the observations only.
            rpc.check([("eth_call", [{"to": address, "data": "0x"+tags["available"].hex()}, "latest"],
                        raw(available(values)))], "view")
            return
        stored = {k: int(rpc.call("eth_getStorageAt", address, raw(i), "latest"), 16)
                  for k, i in layout.items()}
        if unpack:
            stored = unpack(stored)
        decoded = {k: decode(tree, stored) for k, tree in derived.items()}
        assert stored | decoded == values, (stored, decoded, values)
        reads = [("eth_getBalance", [address, "latest"], "0x0")]
        if views:
            for method, result in views(values).items():
                view = {"to": address, "data": "0x"+tags[method].hex()}
                reads.append(("eth_call", [view, "latest"], raw(result)))
        if "available" in tags:
            view = {"to": address, "data": "0x"+tags["available"].hex()}
            reads.append(("eth_call", [view, "latest"], raw(available(values))))
        rpc.check(reads, "committed storage, view and balance")

    check(state)
    gas = {}
    for i, (key, case) in enumerate(cases.items()):
        tx = {"to": address, "from": users[i % 2], "gas": base["gas"], "data": case["input"],
              "value": hex(case["value"])}
        mode = case["static"]
        if mode:
            reading = mode == "return"
            static(rpc, tx, users[2], dict(ok=mode != "revert", group="read" if reading else "write",
                                           output=case["output"] if reading or mode == "revert" else "0x"))
        receipt = execute(rpc, tx, (case["status"], case["output"]))
        check(case["state"])
        gas[key] = int(receipt["gasUsed"], 16)
    return dict(init_bytes=len(init), runtime_bytes=len(rt), init_sha256=digest(init),
                runtime_sha256=digest(rt), deploy_value=int(failed["gasUsed"], 16),
                deploy=int(deployed["gasUsed"], 16), gas=gas)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def compare(rpc, name, package):
    tags, variants = images(rpc, name)
    variants.insert(0, (*package, ["auto"]))
    cases = scenario(name, tags)
    results = []
    for slots, derived, (init, rt), labels in variants:
        print(name, labels[0], end=" ", flush=True)
        with isolated(rpc):
            row = measure(rpc, init, rt, slots, derived, START[name], tags, cases)
        print(row["runtime_bytes"], row["deploy"], *(row["gas"][k] for k in ("initial", "first", "again")))
        results.append(dict(labels=labels, slots=slots, derived=derived, **row))
    files = [source(name)] + [toolchain.HERE / f"{name}.{ext}" for ext in ("sol", "lithe")]
    return dict(source_sha256={str(p.relative_to(ROOT)): digest(p.read_bytes()) for p in files},
                initial=START[name], cases=cases, measurements=results)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    flags = parser.add_mutually_exclusive_group(required=True)
    flags.add_argument("--write", action="store_true")
    flags.add_argument("--check", action="store_true")
    parser.add_argument("--packages", type=Path, help="verify existing Allocation and Reserve packages here")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    report = dict(tools=toolchain.activate(), hardfork="Cancun")
    with TemporaryDirectory() as tmp:
        packages = {n: package(n, args.packages or Path(tmp), args.packages is not None) for n in METHODS}
        with chain.anvil() as rpc:
            check_gas_schedule(rpc)
            print("contract settings runtime_B deploy_gas initial_view first_write second_write")
            for n in METHODS:
                report[n] = compare(rpc, n, packages[n])
    encoded = json.dumps(report, indent=2) + "\n"
    if args.write:
        OUTPUT.write_text(encoded)
    elif OUTPUT.read_text() != encoded:
        raise SystemExit(f"measurement differs from {OUTPUT}")


if __name__ == "__main__":
    main()

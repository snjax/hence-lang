"""Compare the same scalar DSL before and after guard scheduling on Cancun Anvil."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

import auto_arguments
from auto_compare import digest, images, measure, raw, source
from run import MAX, chain, check_gas_schedule, hexfile, isolated, toolchain, word

sys.path.insert(0, str(toolchain.ROOT / "scripts"))
import auto

OUTPUT = toolchain.HERE / "results/denials.json"
MODES = {"before": False, "after": True}
INITIAL = {"remaining": 10_000}
METHODS = {"available": (0, True), "redeem": (1, True), "claim": (2, False),
           "reserve": (2, False), "withdraw": (1, False)}


def scenario(rpc):
    def encode(signature, *args):
        return bytes.fromhex(rpc.keccak(signature.encode())[2:10]) + b"".join(map(word, args))

    remaining = INITIAL["remaining"]
    cases = {}
    view = encode("available()")
    redeem = encode("redeem(uint256)")
    withdraw = encode("withdraw(uint256)")
    claim = encode("claim(uint256,uint256)")
    reserve = encode("reserve(uint256,uint256)")

    def add(key, method, *args, value=0, suffix=b""):
        nonlocal remaining
        data = method + b"".join(map(word, args)) + suffix
        ok, output, reading = False, "0x", False
        if not value and method == view:
            ok, output, reading = True, raw(remaining), True
        if not value and method in (redeem, claim, reserve, withdraw):
            n = args[0]
            if method == redeem:
                ok = 0 < n <= remaining
            elif n > remaining or (method == claim and n > args[1]):
                output = "0x" + encode("Invalid(uint256)", n).hex()
            elif (method == reserve and args[1] == 0) or (method == withdraw and n == 0):
                output = "0x" + encode("Closed()").hex()
            else:
                ok = True
            if ok:
                remaining -= n
                if method == redeem:
                    output = raw(remaining)
        mode = "return" if reading else "staticViolation" if ok else "revert"
        cases[key] = dict(input="0x"+data.hex(), value=value, status=ok, output=output,
                          static=None if value else mode, state={"remaining": remaining})

    add("initial", view)
    add("first", claim, 1200, 1300)
    add("again", claim, 350, 350, suffix=b"\xff")
    add("zero", claim, 0, 0)
    add("limit", claim, 86, 85)
    add("storage", claim, 8451, 8451)
    add("both", claim, MAX, 0)
    add("reserve", reserve, 123, 1)
    add("closed", reserve, 1, 0)
    add("priority", reserve, MAX, 0)
    add("redeem", redeem, 200)
    add("empty", redeem, 0)
    add("excess", redeem, MAX)
    add("withdraw", withdraw, 99)
    add("withdrawEmpty", withdraw, 0)
    add("withdrawLarge", withdraw, MAX)
    add("short", claim + word(MAX) + word(1)[:-1])
    add("value", claim, 123, 122, value=1)
    add("unknown", b"\xff"*4, 88, 50)
    add("noSelector", b"")
    add("all", claim, remaining, MAX)
    add("depleted", claim, 1, 2)
    add("withdrawOnEmpty", withdraw, 0)
    add("final", view)
    return cases


def compare(name, paths):
    rows = {}
    plans = {mode: json.loads((p / "plan.json").read_bytes()) for mode, p in paths.items()}
    assert plans["before"]["mode"] == plans["after"]["mode"]
    assert all(plan[k] == plans["before"][k] for plan in plans.values() for k in ("slots", "derived"))
    assert len({(p / "abi.json").read_bytes() for p in paths.values()}) == 1
    if name == "Authority":
        for mode, path in paths.items():
            gas = auto_arguments.check(path)
            init = hexfile(path / "creation.hex")
            rt = hexfile(path / "runtime.hex")
            rows[mode] = dict(init_bytes=len(init), runtime_bytes=len(rt), init_sha256=digest(init),
                              runtime_sha256=digest(rt), deploy=gas.pop("deploy"), gas=gas)
        old, new = rows.values()
        assert new["deploy"] < old["deploy"]
        assert all(new["gas"][k] <= g for k, g in old["gas"].items())
        assert new["gas"]["denied"] < old["gas"]["denied"]
        return dict(source_sha256=digest(source(name).read_bytes()), measurements=rows)
    references = []
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        tags, variants = images(rpc, name, methods=METHODS, initial=INITIAL)
        assert all(plans[k]["mode"] == k for k in ("local", "fused"))
        cases = scenario(rpc)
        for mode, path in paths.items():
            init = hexfile(path / "creation.hex")
            rt = hexfile(path / "runtime.hex")
            plan = plans[mode]
            with isolated(rpc):
                rows[mode] = measure(rpc, init, rt, plan["slots"], plan["derived"],
                                     INITIAL, tags, cases)
            rows[mode]["router"] = plan["mode"]
            print(name, mode, rows[mode]["runtime_bytes"], rows[mode]["deploy"], rows[mode]["gas"])
        for slots, derived, (init, rt), labels in variants:
            with isolated(rpc):
                row = measure(rpc, init, rt, slots, derived, INITIAL, tags, cases)
            print(name, labels[0], row["runtime_bytes"], row["deploy"],
                  *(row["gas"][k] for k in ("first", "limit", "withdraw", "withdrawEmpty")))
            references.append(dict(labels=labels, slots=slots, derived=derived, **row))
    old, new = rows["before"], rows["after"]
    for key, case in cases.items():
        if case["status"]:
            assert new["gas"][key] <= old["gas"][key], key
    for key in ("limit", "both", "withdrawEmpty", "withdrawOnEmpty"):
        assert old["gas"][key] - new["gas"][key] >= 2000, key
    # Equal weights, one first successful transaction for each ABI method.
    # Compare whole images, including deploy, without per-method selection.
    first_by_tag = {}
    for key, case in cases.items():
        if case["status"]:
            first_by_tag.setdefault(case["input"][2:10], key)
    assert len(first_by_tag) == len(METHODS)
    first = [first_by_tag[tag.hex()] for tag in tags.values()]
    for row in [*rows.values(), *references]:
        row["first_success_sum"] = sum(row["gas"][key] for key in first)
    for key in ("deploy", "first_success_sum"):
        assert rows["local"][key] < min(row[key] for row in references), key
    files = [source(name)] + [toolchain.HERE / f"{name}.{ext}" for ext in ("sol", "lithe")]
    return dict(source_sha256={str(p.relative_to(toolchain.ROOT)): digest(p.read_bytes()) for p in files},
                initial=INITIAL, cases=cases, first_success=first,
                measurements=rows, references=references)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    flags = p.add_mutually_exclusive_group(required=True)
    flags.add_argument("--check", action="store_true")
    flags.add_argument("--write", action="store_true")
    args = p.parse_args()
    if not __debug__:
        p.error("assertions must be enabled")
    report = dict(tools=toolchain.activate(), hardfork="Cancun")
    with TemporaryDirectory() as tmp:
        for name in ("Redemption", "Authority"):
            paths = {mode: auto.build(source(name), Path(tmp)/f"{name}-{mode}", fast_guards=opt)
                     for mode, opt in MODES.items()}
            if name == "Redemption":
                for router in ("fused", "local"):
                    paths[router] = auto.build(source(name), Path(tmp)/f"{name}-{router}", router=router)
            report[name] = compare(name, paths)
    encoded = json.dumps(report, indent=2) + "\n"
    if args.write:
        OUTPUT.write_text(encoded)
    elif OUTPUT.read_text() != encoded:
        raise SystemExit(f"measurement differs from {OUTPUT}")


if __name__ == "__main__":
    main()

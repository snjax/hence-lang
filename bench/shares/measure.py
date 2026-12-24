"""Check the accounts package, then replay a balance history on Cancun Anvil."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))

from fixed_profile import ROOT, calls, compare, digest, measure, raw, references, summary, with_lock
from run import MAX, chain, check_gas_schedule, hexfile, isolated, toolchain, word

ENGINE = "accounts"
SOURCE = ROOT / "examples/fixed/Shares.lean"


def package(path, expected_calls, verify, weights=()):
    args = [SOURCE, path, "--engine", ENGINE]
    flags = ["--expected-calls", str(expected_calls)] if expected_calls is not None else []
    for entry in weights:
        flags.extend(["--call-weight", entry])
    driver = [sys.executable, ROOT / "scripts/hence_alpha.py"]
    subprocess.run([*driver, "build", *args, *flags], check=True, cwd=ROOT)
    if verify:
        subprocess.run([*driver, "verify", *args], check=True, cwd=ROOT)
    # The public accounts profile implies --deploy --conserve. Require the
    # conservation-backed write plan too, since verify also accepts older plans.
    assert "Accounts.Conserved columns" in (path / "Expected.lean").read_text()
    assert "Accounts.Funded columns" in (path / "Certificate.lean").read_text()
    return (digest(SOURCE.read_bytes()), 0, json.loads((path / "abi.json").read_bytes()),
            hexfile(path / "creation.hex"), hexfile(path / "runtime.hex"))


def history(_name, tags, users, _topic):
    """Model the supply as a sum, independently of the cached total in the EVM."""
    alice, bob, carol = (int(s, 16) for s in users)
    high = (1 << 160) - 1
    balances = dict.fromkeys((alice, bob, carol, 0, high), 0)
    cases = {}

    def state():
        total = sum(balances.values())
        assert 0 <= total <= MAX and min(balances.values()) >= 0
        return dict(total=total, balances={f"0x{a:040x}": v for a, v in balances.items()})

    def record(key, data, status=False, *, sender=0, value=0, mode="invalid", result=None):
        assert key not in cases
        cases[key] = dict(input="0x"+data.hex(), sender=sender, value=value, status=status, mode=mode,
                          output="0x" if result is None else raw(result), logs=[], state=state())

    def call(key, method, *args, sender=0, tail=b""):
        data = tags[method] + b"".join(map(word, args)) + tail
        if method in ("totalSupply", "balanceOf"):
            result = sum(balances.values()) if method == "totalSupply" else balances[args[0]]
            record(key, data, True, sender=sender, mode="view", result=result)
            return
        who = int(users[sender], 16)
        n = args[-1]
        if method == "joinPool":
            ok = sum(balances.values()) + n <= MAX
            if ok:
                balances[who] += n
        else:
            assert method in ("leavePool", "send")
            ok = n <= balances[who]
            if ok:
                balances[who] -= n
                if method == "send":
                    balances[args[0]] += n
        record(key, data, ok, sender=sender, mode="update")

    initial = state()
    call("empty_supply", "totalSupply")
    call("empty_balance", "balanceOf", alice)
    call("join_first", "joinPool", 100)
    call("join_again", "joinPool", 10)
    call("send_new", "send", bob, 30)
    call("send_existing", "send", bob, 1)
    call("send_back", "send", alice, 5, sender=1)
    call("other_balance", "balanceOf", bob, tail=b"\xff")
    call("send_self_overdraft", "send", bob, 27, sender=1)
    call("send_overdraft", "send", carol, 27, sender=1)
    call("send_all", "send", alice, 26, sender=1)
    call("leave_empty", "leavePool", 1, sender=1)
    call("leave_partial", "leavePool", 10)
    call("leave_all", "leavePool", 100, tail=b"\x01")
    call("join_max", "joinPool", MAX)
    call("send_self_max", "send", alice, MAX)
    call("join_total_overflow", "joinPool", 1, sender=1)
    call("join_owner_overflow", "joinPool", 1)
    call("send_zero", "send", bob, 0, sender=1)
    call("send_zero_address", "send", 0, 1)
    call("send_high_address", "send", high, 2, tail=b"\xab\xcd")
    call("send_third", "send", carol, 3)
    call("leave_overdraft", "leavePool", MAX)
    call("full_supply", "totalSupply", tail=b"\x00")
    call("join_zero", "joinPool", 0, tail=b"\xff")
    call("leave_zero", "leavePool", 0, sender=1)

    for method, args in (("joinPool", [0]), ("leavePool", [1]), ("send", [bob, 1]),
                         ("totalSupply", []), ("balanceOf", [bob])):
        data = tags[method] + b"".join(map(word, args))
        record(method+"_short", data[:-1])
        record(method+"_value", data, value=1)
    dirty = word(bob | (1 << 160))
    record("balance_dirty", tags["balanceOf"] + dirty)
    record("send_dirty", tags["send"] + dirty + word(1))
    record("empty", b"")
    assert b"\xff"*4 not in tags.values()
    record("unknown", b"\xff"*4 + word(1))
    return initial, cases


def checks(rpc, address, tags, initial, kind):
    """Check every observed address in both the public interface and raw storage."""
    direct = kind == ENGINE
    total_slot = raw(1 if direct else 0)
    slots = {}
    for owner in initial["balances"]:
        a = int(owner, 16)
        slots[owner] = raw(a+2) if direct else rpc.keccak(word(a) + word(1))

    def check(state):
        queries = [("eth_getBalance", [address, "latest"], "0x0")]

        def field(tag, args, key, value):
            data = "0x" + (tags[tag] + args).hex()
            queries.append(("eth_call", [dict(to=address, data=data), "latest"], raw(value)))
            queries.append(("eth_getStorageAt", [address, key, "latest"], raw(value)))

        field("totalSupply", b"", total_slot, state["total"])
        for owner, value in state["balances"].items():
            field("balanceOf", word(int(owner, 16)), slots[owner], value)
        rpc.check(queries, "supply, balances, storage and ETH")
    return check


def probes(rpc, result, abi):
    """Run the same references with a zero write before local business checks."""
    with TemporaryDirectory() as tmp:
        for ext in ("sol", "lithe"):
            filename = "Shares." + ext
            source = with_lock("Shares", ext, (HERE / filename).read_text())
            if ext == "sol":
                assert source.count("locked = 1; _; locked = 0;") == 1
                source = source.replace("locked = 1; _; locked = 0;", "locked = 0; _;")
            else:
                assert source.count("transient.guard.locked := true;") == 3
                assert source.count("transient.guard.locked := false;") == 3
                source = source.replace("  transient.guard.locked := false;\n", "")
                source = source.replace("transient.guard.locked := true;", "transient.guard.locked := false;")
            (Path(tmp) / filename).write_text(source)
        hashes, images = references("Shares", False, abi, result["selectors"], sources=Path(tmp))
    result["source_sha256"]["probe"] = hashes
    tags = {s.split("(")[0]: bytes.fromhex(h) for s, h in result["selectors"].items()}
    for (init, runtime), labels in images.items():
        with isolated(rpc):
            row = measure(rpc, result["users"], tags, result["initial"], result["cases"],
                          init, runtime, "guarded", checks=checks)
        # Keep the static exception on arithmetic failure. Reference
        # modifiers only run after the ABI decoder has accepted an input.
        candidate = result["measurements"][0]
        assert row["static_exceptions"] == candidate["static_exceptions"], labels
        assert row["transient"] == {
            k: 0 if c["mode"] == "invalid" else candidate["transient"][k]
            for k, c in result["cases"].items()
        }, labels
        result["measurements"].append(dict(kind="probe", labels=labels, **row))


def transactions(contracts):
    """Append minima for the static probe to the two historical controls."""
    lines = calls(contracts, ENGINE, variants=("default",)).splitlines()
    table = [lines[0] + "\tprobe_solc\tprobe_solar\tprobe_lithe\taccounts_minus_probe_best"]
    probes = [r for r in contracts["Shares"]["measurements"] if r["kind"] == "probe"]
    for line in lines[1:]:
        _, key, _, candidate, *_ = line.split("\t")
        minima = [min((r["gas"] if key in r["gas"] else r)[key] for r in probes
                      if any(label.startswith(family+"/") for label in r["labels"]))
                  for family in ("solc", "solar", "lithe")]
        table.append("\t".join(map(str, [line, *minima, int(candidate) - min(minima)])))
    return "\n".join(table)+"\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    flags = parser.add_mutually_exclusive_group(required=True)
    flags.add_argument("--write", action="store_true")
    flags.add_argument("--check", action="store_true")
    parser.add_argument("--expected-calls", type=int, default=100, metavar="N",
                        help="forecast number of selector hits for dispatch choice (default 100)")
    parser.add_argument("--call-weight", action="append", default=[], metavar="METHOD=N",
                        help="forecast weights, repeatable. Defaults to a uniform mix.")
    parser.add_argument("--verify", action="store_true",
                        help="also independently recheck both packages after each fresh build")
    parser.add_argument("--results", type=Path, default=HERE,
                        help="directory of the three result files (default bench/shares)")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    if args.expected_calls < 0:
        parser.error("--expected-calls must be nonnegative")
    versions = toolchain.activate()
    with TemporaryDirectory() as tmp:
        build = package(Path(tmp) / "forecast", args.expected_calls, args.verify, args.call_weight)
        baseline = package(Path(tmp) / "default", None, args.verify)
        assert baseline[:3] == build[:3]
        with chain.anvil() as rpc:
            check_gas_schedule(rpc)
            result = compare(rpc, "Shares", build, ENGINE, history=history, checks=checks, sources=HERE,
                             extra={baseline[3:]: ["default"]})
            probes(rpc, result, build[2])
    candidate, default = result["measurements"][:2]
    assert candidate["kind"] == default["kind"] == ENGINE
    label = f"{ENGINE}/{args.expected_calls}"
    if args.call_weight:
        label += "/" + ",".join(args.call_weight)
    candidate["labels"] = [label]
    for field in ("transient", "static_exceptions", "accepts_extra_init_byte"):
        assert default[field] == candidate[field]
    for key, case in result["cases"].items():
        if case["mode"] == "update":
            assert key in candidate["static_exceptions"], key
            assert candidate["transient"][key] == 200, key
        else:
            assert candidate["transient"][key] == 100, key
    contracts = {"Shares": result}
    report = dict(tools=versions, hardfork="Cancun", engine=ENGINE, trust_policy="kernel",
                  conserve=True, expected_calls={label: args.expected_calls, "default": None},
                  call_weight=args.call_weight, contracts=contracts)
    table = summary(contracts, ENGINE)
    print(table, end="")
    if args.write:
        args.results.mkdir(parents=True, exist_ok=True)
    for file, text in (("measurements.json", json.dumps(report, indent=2)+"\n"),
                       ("summary.tsv", table), ("calls.tsv", transactions(contracts))):
        path = args.results / file
        if args.write:
            path.write_text(text)
        elif path.read_text() != text:
            raise SystemExit(f"measurement differs from {path}")


if __name__ == "__main__":
    main()

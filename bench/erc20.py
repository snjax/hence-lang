"""Nine-method ERC-20 on Cancun, starting from the certified FixedToken artifact."""
import argparse
import hashlib
import json
from pathlib import Path

from run import chain, check_gas_schedule, execute, hexfile, isolated, toolchain

EXPERIMENT = toolchain.ROOT / "experiment"
CREATION = EXPERIMENT / "token/creation.hex"
RUNTIME = EXPERIMENT / "dispatch/erc20.runtime.hex"
# Decoded byte digests in experiment/token/README.md.
FIXED = ("8531f495d7f2f4b43798544aad3bf530b33087b365c235664ea3aca2f9775120",
         "35a958a01d0b871cdd5bda310ba872d671fb469625af985e1fa8fbabd1c7d3bf")
CONFIG = {"name": "Formal Token", "symbol": "FMT", "decimals": 18,
          "supply": 10**24, "typedBalance": True}
ABI = json.loads((EXPERIMENT / "erc20/abi.json").read_text())
SELECTORS = json.loads((EXPERIMENT / "dispatch/erc20.selectors.json").read_text())
METHODS = {item["name"]: item["stateMutability"] for item in ABI if item["type"] == "function"}


def digests(creation, runtime):
    return hashlib.sha256(creation).hexdigest(), hashlib.sha256(runtime).hexdigest()


def check_decoder(rpc, init):
    """Exercise all length cutoffs and selector bits separately from gas totals."""
    with isolated(rpc):
        deployment = rpc.send(init)
        assert deployment["status"] == "0x1"
        base = {"from": init["from"], "to": deployment["contractAddress"], "gas": hex(1_000_000)}

        def query(data):
            return rpc.query(dict(base, data="0x" + data))

        def unknown(selector, args):
            raw = f"{selector:08x}"
            assert raw not in SELECTORS.values()
            assert query(raw + args) == (False, "0x"), raw

        for entry in ABI:
            if entry["type"] != "function":
                continue
            selector = SELECTORS[chain.signature(entry)]
            args = "".join(chain.word(init["from"] if arg["type"] == "address" else 0)
                           for arg in entry["inputs"])
            full = selector + args
            canonical = query(full)
            assert canonical[0] and query(full + "0180ff") == canonical, entry
            for size in range(0, len(full), 2):
                assert query(full[:size]) == (False, "0x"), (entry, size // 2)
            for bit in range(32):
                unknown(int(selector, 16) ^ (1 << bit), args)

        # Exercise all five-bit table slots with enough calldata for any method.
        for slot in range(32):
            unknown((slot << 27) + 1, chain.word(init["from"]) * 2 + chain.word(0))


def measure(rpc, creation, runtime):
    token = {"creation": "0x" + creation.hex(), "runtime": "0x" + runtime.hex(),
             "abi": ABI, "selectors": SELECTORS}
    creator = rpc.call("eth_accounts")[0]
    init = {"from": creator, "gas": hex(8_000_000), "data": token["creation"]}
    with isolated(rpc):
        reason = rpc.keccak(b"ERC20InvalidReceiver(address)")[:10] + chain.word(0)
        assert rpc.query({**init, "from": chain.ZERO}) == (False, reason)
        rpc.call("anvil_setBalance", chain.ZERO, "0x1")
        assert rpc.query({**init, "from": chain.ZERO, "value": "0x1"}) == (False, "0x")
        failure = execute(rpc, dict(init, value="0x1"), (False, "0x"))

    check_decoder(rpc, init)
    # Each of these starts at the same snapshot and checks the exact installed
    # runtime, every return and revert, logs, views and storage at every step.
    scenarios = chain.measure(rpc, token, CONFIG)
    validation = chain.measure(rpc, token, CONFIG, validation_only=True)
    assert scenarios["deployment"] == validation["deployment"]
    groups = {"write": {}, "read": {}, "revert": {}}
    observed = []
    for suite in (scenarios, validation):
        for step in suite["steps"]:
            name = step["label"]
            if step["sender"] == chain.ZERO:
                assert not step["success"] and name not in suite["gas"]
                observed.append(name)
                continue
            if step["success"]:
                method = next(k for k, v in SELECTORS.items() if v == step["calldata"][2:10])
                group = "read" if METHODS[method.split("(")[0]] in ("view", "pure") else "write"
            else:
                group = "revert"
            assert name not in groups[group], name
            groups[group][name] = suite["gas"][name]
    init_digest, code_digest = digests(creation, runtime)
    return {
        "creation_bytes": len(creation), "runtime_bytes": len(runtime),
        "creation_sha256": init_digest, "runtime_sha256": code_digest,
        "deploy": scenarios["deployment"]["gas"], "deploy_with_value": int(failure["gasUsed"], 16),
        "totals": {key: sum(rows.values()) for key, rows in groups.items()},
        "calls": groups, "eth_call_only": observed,
    }


def run(creation, runtime, verify_identity):
    if verify_identity and digests(creation, runtime) != FIXED:
        raise ValueError("candidate SHA256 differs from experiment/token/README.md")
    versions = toolchain.activate()
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        assert SELECTORS == {chain.signature(e): rpc.keccak(chain.signature(e).encode())[2:10]
                             for e in ABI if e["type"] == "function"}
        variants = {(creation, runtime): ["candidate"]}
        for compiler, (init, deployed, identifiers) in toolchain.builds("FixedToken"):
            assert identifiers == SELECTORS, (compiler, identifiers)
            variants.setdefault((bytes.fromhex(init), bytes.fromhex(deployed)), []).append(compiler)
        print(f"{'first equivalent config':26} {'init':>5} {'code':>5} {'deploy':>7} "
              f"{'writes':>9} {'reads':>7} {'reverts':>8}")
        results = []
        for (init, deployed), labels in variants.items():
            try:
                row = measure(rpc, init, deployed)
            except Exception as error:
                raise RuntimeError(f"Measurement failed for {labels}") from error
            results.append({"settings": labels, **row})
            totals = row["totals"]
            print(f"{labels[0]:26} {len(init):5} {len(deployed):5} {row['deploy']:7} "
                  f"{totals['write']:9} {totals['read']:7} {totals['revert']:8}", flush=True)
    return {"contract": "FixedToken", "tools": versions, "fork": "cancun",
            "matches_fixed_digests": digests(creation, runtime) == FIXED, "results": results}


def compare(rows, require_group_win):
    candidate = rows[0]
    # Repeated bytecode from a different compiler counts as a tie.
    others = rows if len(candidate["settings"]) > 1 else rows[1:]
    failures = []
    if candidate["deploy"] >= min(row["deploy"] for row in others):
        failures.append("deploy")
    for group, calls in candidate["calls"].items():
        assert all(calls.keys() == row["calls"][group].keys() for row in others)
        gaps = {key: gas - min(row["calls"][group][key] for row in others)
                for key, gas in calls.items()}
        wins = sum(gap < 0 for gap in gaps.values())
        worst = max(gaps, key=gaps.get)
        print(f"{group}: cheaper in {wins}/{len(calls)}, largest gas delta vs best "
              f"{worst} {gaps[worst]:+d}")
        if candidate["totals"][group] >= min(row["totals"][group] for row in others):
            failures.append(group)
    if failures and require_group_win:
        raise ValueError(f"candidate is not cheaper in {failures}")


def main():
    if not __debug__:
        raise RuntimeError("Assertions required. Run without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--creation", type=Path)
    parser.add_argument("--runtime", type=Path)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--check", type=Path, help="require identical reference JSON")
    parser.add_argument("--require-group-win", action="store_true",
                        help="require lower deployment and lower write, read and revert totals")
    args = parser.parse_args()
    if bool(args.creation) != bool(args.runtime):
        parser.error("pass both --creation and --runtime or neither")
    report = run(hexfile(args.creation or CREATION), hexfile(args.runtime or RUNTIME),
                 verify_identity=not args.creation)
    if args.check and report != json.loads(args.check.read_text()):
        raise ValueError(f"measurement changed from {args.check}")
    if args.output:
        args.output.write_text(json.dumps(report, indent=2) + "\n")
    compare(report["results"], args.require_group_win)


if __name__ == "__main__":
    main()

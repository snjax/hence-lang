"""Deploy the same pool and replay a two-provider ERC-20 history on Cancun."""
import argparse
import json
from dataclasses import dataclass
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
from types import ModuleType

from fixed_profile import RESULTS, SOURCES, canonical, package
from measured_compilers import TOOLS, add_references, alternatives, tsv
from measured_market import ROOT, digest, hexfile
from run import MAX, chain, check_gas_schedule, execute, intrinsic, toolchain
from allowance_fixture import encode, word
from fixed_token_fixture import TokenChain, check_call
import test_liquidity_market_evm as market
import test_pool_shares_evm as pool
import share_pool as share


@dataclass(frozen=True)
class Profile:
    name: str
    scenario: ModuleType
    peers: int
    out: Path
    strict: bool = False


MARKET = Profile("LiquidityMarket", market, 3, RESULTS / "liquidity_compilers")
POOL = Profile("PoolShares", pool, 2, RESULTS / "pool_shares_compilers")
SHARE = Profile("SharePool", share, 2, RESULTS / "share_pool_compilers" / "strict", True)
CALL = Profile("SharePool", share, 2, RESULTS / "share_pool_compilers" / "call")


def surface(abi, profile):
    ctor, = (x for x in abi if x["type"] == "constructor")
    assert not ctor.get("outputs") and ctor["stateMutability"] == "nonpayable"
    assert [p["type"] for p in ctor["inputs"]] == ["address"] * profile.peers
    expected = []
    for name, sig in profile.scenario.PUBLIC.items():
        params = sig.partition("(")[2][:-1]
        inputs = tuple((kind, None) for kind in params.split(",") if kind)
        outputs, mode = (("uint256",), "view") if name in profile.scenario.VIEWS else ((), "nonpayable")
        if profile.scenario is share and name in share.MOVES:
            outputs = ("bool",)
        expected.append(("function", name, inputs, outputs, mode, None))
    if profile.scenario is share:
        fields = (("address", True), ("address", True), ("uint256", False))
        expected.extend(("event", event, fields, (), None, False) for event in ("Approval", "Transfer"))
    assert canonical([x for x in abi if x != ctor]) == sorted(expected)


def checked_image(path, verify, profile):
    source, native, abi, init, rt = package(profile.name, path, verify, "fixed",
                                            expected_calls=None if verify else 100,
                                            allow_constructor_suffix=profile.scenario is share,
                                            optimize=profile.scenario is share)
    assumptions = json.loads((path / "assumptions.json").read_bytes())
    assert assumptions["profile"] == "abi-only" and assumptions["acknowledgement"] == "true-only"
    if profile.scenario is share:
        assert assumptions["totality"] == "PairHistory.Total"
        assert assumptions["requires"] == ["LP.Separate", "PairHistory.Covers", "Coverage.SupportedSeries"]
    else:
        assert assumptions["requires"] == "Coverage.SupportedSeries"
    info = dict(source_sha256=source, native_obligations=native, abi=abi,
                trust_sha256=digest((path / "trust.json").read_bytes()),
                assumptions_sha256=digest((path / "assumptions.json").read_bytes()))
    return init, rt, info


def candidates(path, verify, profile):
    init, rt, info = checked_image(path, verify, profile)
    surface(info["abi"], profile)
    info.update(sources={}, token={})
    for part in ("creation", "runtime"):
        info["token"][part] = digest(hexfile(ROOT / f"backend/token.{part}.hex"))
    images = {(init, rt): ["fixed"]}
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        tags = {sig: rpc.keccak(sig.encode())[2:10] for sig in profile.scenario.PUBLIC.values()}
    add_references(profile.name, references(profile), tags, lambda abi: surface(abi, profile), info, images)
    return images, info


def references(profile):
    refs = {}
    for ext in ("sol", "lithe"):
        text = (share.reference(SOURCES, ext, strict=profile.strict) if profile.scenario is share
                else (SOURCES/f"{profile.name}.{ext}").read_text())
        refs[ext] = alternatives(text, ext == "sol", True)
    if profile.peers == 2:
        # Also give both Solidity compilers the same direct slots as Fixed.
        # Indices are validated addresses or the caller.
        direct = refs["sol"]["eager"]
        balances = "mapping(address => uint256) private shares"
        assert direct.count(balances) == 1
        direct = direct.replace(balances, "uint256[2**160] private shares")
        for owner in (("msg.sender", "owner", "dst") if profile.scenario is share else ("msg.sender", "owner")):
            assert f"shares[{owner}]" in direct
            direct = direct.replace(f"shares[{owner}]", f"shares[uint160({owner})]")
        refs["sol"].update({f"{key}-array": text for key, text in alternatives(direct, True, True).items()})
        if profile.scenario is share:
            tagged = share.direct_limits(SOURCES, direct)
            refs["sol"].update({f"{key}-tag": text for key, text in alternatives(tagged, True, True).items()})
    return refs


class History:
    """Compare the full receipt history and all child calls, ignoring only forwarded gas."""
    def __init__(self, rpc, init, profile, *, strict=False):
        self.strict = strict
        self.profile = profile
        self.rpc = rpc
        self.prefix = "0x"+init.hex()
        self.market = None
        self.history = []
        self.cost = []
        self.names = {rpc.keccak(sig.encode())[:10]: key for key, sig in profile.scenario.PUBLIC.items()}
        self.phases = []
        self.lock = None

    def __getattr__(self, key):
        return getattr(self.rpc, key)

    def check_trace(self, tx, receipt, method, trace):
        txid = receipt["transactionHash"]
        tree = self.rpc.call("debug_traceTransaction", txid, {"tracer": "callTracer"})
        frames = tree.get("calls", [])
        for child in frames:
            assert not child.get("calls") and child["type"] in ("CALL", "STATICCALL")
        # The amount of gas forwarded differs between compilers. Compare the
        # actual charge and every other field including return data and errors.
        children = [{k: v for k, v in child.items() if k != "gas"} for child in frames]
        if receipt["status"] == "0x1":
            steps = [op for op in trace["structLogs"] if op["depth"] == 1]
            boundaries = [i for i, s in enumerate(steps) if s["op"] in ("TLOAD", "TSTORE", "CALL", "STATICCALL")]
            gates = [steps[i] for i in boundaries]
            kinds = [c["type"] for c in children]
            view = method in self.profile.scenario.VIEWS
            expected = ["TLOAD", *kinds] if view else ["TLOAD", "TSTORE", *kinds, "TSTORE"]
            local = self.profile.scenario is share and method in share.MOVES
            if local:
                assert not kinds
                expected = ["TLOAD", "TSTORE"] if self.strict else ["TLOAD"]
                if method == "approve" and [g["op"] for g in gates] == ["TLOAD"]:
                    # A plain assignment traps at the write itself. Checked
                    # transfers still need TSTORE before any possible rejection.
                    store, = (i for i, s in enumerate(steps) if s["op"] == "SSTORE")
                    assert boundaries[0] < store and int(steps[store]["stack"][-2], 16) == int(tx["data"][-64:], 16)
                    assert not any(s["op"].startswith("LOG") for s in steps[:store])
                    expected = ["TLOAD"]
            assert [g["op"] for g in gates] == expected, (method, [g["op"] for g in gates], expected)
            if self.lock is None:
                self.lock = gates[0]["stack"][-1]
            assert gates[0]["stack"][-1] == self.lock
            if not view:
                flags = [0]*(len(gates)-1) if local else [1, 0]
                for gate, flag in zip((g for g in gates if g["op"] == "TSTORE"), flags, strict=True):
                    assert gate["stack"][-1] == self.lock and int(gate["stack"][-2], 16) == flag
            # Gross pool execution only. Split just after each CALL/STATICCALL,
            # removing the ERC-20 gas. Refunds affect the receipt separately.
            edges = [0] + [i+1 for i in boundaries if steps[i]["op"] in ("CALL", "STATICCALL")]
            gas = [steps[i]["gas"] for i in edges] + [steps[-1]["gas"] - steps[-1]["gasCost"]]
            peer_cost = [int(c["gasUsed"], 16) for c in children]
            parts = [a-b-c for a, b, c in zip(gas[:-1], gas[1:], [*peer_cost, 0], strict=True)]
            gross = intrinsic(bytes.fromhex(tx["data"][2:])) + sum(parts) + sum(peer_cost)
            refund = gross - int(receipt["gasUsed"], 16)
            assert refund >= 0 and min(parts) >= 0
            # Count repeated pool slots even with hashed keys. No peer SLOADs.
            reads = [(i, s["stack"][-1]) for i, s in enumerate(steps) if s["op"] == "SLOAD"]
            repeated = len(reads) - len({key for _, key in reads})
            tail = sum(i >= edges[-1] for i, _ in reads) if children else 0
            self.phases.append((method, parts, sum(peer_cost), refund, (len(reads), repeated, tail)))
        return tree.get("output", "0x"), children

    def send(self, tx):
        if self.market and tx.get("to") == self.market:
            dump = self.rpc.call("debug_traceCall", tx, "latest", {"disableStorage": True, "disableMemory": True})
        receipt = self.rpc.send(tx)
        gas = int(receipt["gasUsed"], 16)
        data = tx["data"]
        ok = int(receipt["status"], 16)
        trace = None
        if "to" not in tx and data.startswith(self.prefix):
            assert not self.market and ok and len(data) == len(self.prefix)+64*self.profile.peers
            self.market = receipt["contractAddress"]
            data = "0x"+data[len(self.prefix):]
            method = "create"
        elif self.market and tx.get("to") == self.market:
            method = self.names[data[:10]]
            trace = self.check_trace(tx, receipt, method, dump)
        else:
            method = "fixture"
            trace = gas
        self.history.append((method, ok, dict(tx, data=data), receipt["contractAddress"], chain.logs(receipt), trace))
        self.cost.append(gas)
        return receipt


def controls(record, init, rt):
    _, _, tx, *_ = next(h for h in record.history if h[0] == "create")
    args = tx["data"][2:]
    scenario = record.profile.scenario
    tokens = [args[i:i+64] for i in range(0, len(args), 64)]
    prefix = "0x"+init.hex()
    for i, j in combinations(range(len(tokens)), 2):
        peers = tokens.copy()
        peers[j] = peers[i]
        execute(record.rpc, dict(tx, data=prefix+"".join(peers)), (False, "0x"))
    dirty = [(args[:i]+"01"+args[i+2:], 0) for i in range(0, len(args), 64)]
    for payload, value in [(args[:-2], 0), *dirty, (args, 1)]:
        execute(record.rpc, dict(tx, data=prefix+payload, value=hex(value)), (False, "0x"))
    suffix, reply = record.rpc.query(dict(tx, data=prefix+args+"00"))
    assert reply == ("0x"+rt.hex() if suffix else "0x")
    for tag, name in record.names.items():
        data = tag + "00"*32*scenario.METHODS[name]
        for payload, value in [(data[:-2], 0), (data, 1)]:
            execute(record.rpc, dict(tx, to=record.market, data=payload, value=hex(value)), (False, "0x"))
    # Keep additional paths outside the timed history. Probe both arithmetic
    # failures against the final reserves (37, 41) before any allowance check.
    env = TokenChain(record.rpc)
    env.base["gas"] = tx["gas"]
    assets = ["0x"+token[24:] for token in tokens]
    tags = {sig.split("(")[0]: record.keccak(sig.encode())[:10] for sig in
            [*scenario.PUBLIC.values(), "balanceOf(address)", "transfer(address,uint256)",
             "transferFrom(address,address,uint256)", "approve(address,uint256)", "allowance(address,address)"]}

    def data(method, *args):
        return tags[method]+encode(args)

    for n in (MAX//37+1, MAX//41+1):
        reads = env.send(env.deployer, record.market, data("addLiquidity", n, MAX, MAX), ok=False)
        for frame, asset, amount in zip(reads, assets[:2], [37, 41], strict=True):
            assert not check_call(frame, "STATICCALL", record.market, asset,
                                  data("balanceOf", record.market), "0x"+word(amount))

    def deploy(peers):
        create = dict(tx, data=prefix+encode(peers))
        return execute(record.rpc, create, (True, "0x"+rt.hex()))["contractAddress"]

    def log(asset, topic, src, dst, amount):
        sig = record.keccak((topic+"(address,address,uint256)").encode())
        return dict(address=asset, topics=[sig, "0x"+word(src), "0x"+word(dst)], data="0x"+word(amount))

    if scenario is market:
        market.check_lp_replies(env, deploy, assets, data, log)
    if scenario is share:
        share.local_controls(env, deploy, data, record.market, strict=record.strict)
    market.callbacks(env, deploy, data, local_shares=scenario in (pool, share))
    return {"constructor_suffix": suffix}


def tally(record):
    scenario = record.profile.scenario
    rows, costs = [], []
    for (method, ok, tx, *_), gas in zip(record.history, record.cost, strict=True):
        if method == "fixture":
            continue
        args = []
        if method != "create":
            words = tx["data"][10:]
            assert len(words) == 64*scenario.METHODS[method]
            args = [int(words[i:i+64], 16) for i in range(0, len(words), 64)]
        rows.append([method, *args, *(["-"]*(3-len(args))), "ok" if ok else "revert"])
        costs.append(gas)
    assert rows[0][0] == "create" and set(r[0] for r in rows[1:] if r[-1] == "ok") == scenario.METHODS.keys()
    groups = {"liquidity": ("seed", "addLiquidity", "removeLiquidity"),
              "trades": ("sellX", "sellY"), "views": scenario.VIEWS}
    if scenario is share:
        groups["lp"] = share.MOVES
    totals = [sum(g for g, r in zip(costs, rows, strict=True) if r[0] in group) for group in groups.values()]
    assert sum(totals) == sum(costs[1:])
    totals += [sum(g for g, r in zip(costs[1:], rows[1:], strict=True) if r[-1] == result)
               for result in ("ok", "revert")]
    rows.extend([group, "-", "-", "-", "all"] for group in groups)
    rows.extend(["calls", "-", "-", "-", result] for result in ("ok", "revert", "all"))
    rows.append(["deploy+calls", "-", "-", "-", "all"])
    return rows, [*costs, *totals, sum(costs[1:]), sum(costs)]


def measure(path, verify, profile=MARKET):
    versions = toolchain.activate()
    images, report = candidates(path, verify, profile)
    report.update(tools=versions, hardfork="Cancun", images={})
    settings = [["image", "setting", "init_B", "runtime_B", "deploy", "success", "revert", "calls", "total"]]
    phase_rows = [["image", "method", "toCall1", "toCall2", "toCall3", "toCall4", "toCall5",
                   "finish", "marketExecution", "erc20Execution", "refund"]]
    if profile.peers == 2:
        phase_rows[0].extend(["sloads", "repeatedSloads", "sloadsAfterLastCall"])
    receipt_rows = [["method", "arg1", "arg2", "arg3", "status"]]
    best = {t: [] for t in TOOLS}
    baseline = None
    for k, ((init, rt), labels) in enumerate(images.items()):
        name = f"v{k:02}"
        print(name, ", ".join(labels), flush=True)
        with TemporaryDirectory() as tmp, chain.anvil() as rpc:
            assert rpc.call("eth_blockNumber") == "0x0"
            for part, code in (("creation", init), ("runtime", rt)):
                (Path(tmp)/f"{part}.hex").write_text(code.hex())
            strict = profile.strict or k == 0
            record = History(rpc, init, profile, strict=strict)
            profile.scenario.exercise(record, Path(tmp), history_only=True)
            if baseline is None:
                baseline = record.history
            for i, (a, b) in enumerate(zip(baseline, record.history, strict=True)):
                assert a == b, (name, i, a, b)
            tested = controls(record, init, rt)
        report["images"][name] = dict(creation_sha256=digest(init), runtime_sha256=digest(rt), **tested)
        rows, costs = tally(record)
        if k == 0:
            receipt_rows.extend(rows)
        receipt_rows[0].append(name)
        for row, gas in zip(receipt_rows[1:], costs, strict=True):
            row.append(gas)
        for label in labels:
            settings.append([name, label, len(init), len(rt), costs[0], *costs[-4:]])
            best[label.split("/")[0]].append(costs)
        for method, parts, peer_cost, refund, reads in record.phases:
            assert len(parts) <= 6
            phase_rows.append([name, method, *parts[:-1], *(["-"]*(6-len(parts))), parts[-1],
                               sum(parts), peer_cost, refund])
            if profile.peers == 2:
                phase_rows[-1].extend(reads)
    report["history_sha256"] = digest(json.dumps(baseline, sort_keys=True).encode())
    minima = [receipt_rows[0][:5] + list(TOOLS)]
    for i, row in enumerate(receipt_rows[1:]):
        minima.append(row[:5]+[min(v[i] for v in best[t]) for t in TOOLS])
    outputs = {"inputs.json": json.dumps(report, indent=2, sort_keys=True)+"\n",
               "settings.tsv": tsv(settings), "gas.tsv": tsv(receipt_rows),
               "minima.tsv": tsv(minima), "phases.tsv": tsv(phase_rows)}
    if profile == SHARE:
        outputs["requests.json"] = share.requests(baseline)
    return outputs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    choice = parser.add_mutually_exclusive_group()
    choice.add_argument("--pool-shares", action="store_true", help="benchmark PoolShares with internal LP balances")
    choice.add_argument("--share-pool", action="store_true", help="benchmark transferable LP shares with a scoped history proof")
    parser.add_argument("--call-only", action="store_true", help="SharePool references without early static traps")
    parser.add_argument("--package", type=Path, help="verify this Fixed package instead of building one")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        parser.error("enable assertions")
    if args.call_only and not args.share_pool:
        parser.error("--call-only requires --share-pool")
    profile = POOL if args.pool_shares else MARKET
    if args.share_pool:
        profile = CALL if args.call_only else SHARE
    with TemporaryDirectory() as tmp:
        path = args.package.resolve() if args.package else Path(tmp)/profile.name
        outputs = measure(path, bool(args.package), profile)
    print(outputs["minima.tsv"], end="")
    for name, text in outputs.items():
        if args.write:
            profile.out.mkdir(exist_ok=True, parents=True)
            (profile.out / name).write_text(text)
        else:
            assert (profile.out / name).read_text() == text, name


if __name__ == "__main__":
    main()

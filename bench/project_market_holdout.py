"""Check frozen market/token images on a second, quote-heavy Cancun workload."""
import argparse
import csv
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import project_market as pm
from liquidity_compilers import TokenChain, check_call, encode, market, word

OUT = pm.OUT / "holdout"
FRONTIER = pm.OUT / "frontier"
SCOPE = pm.EXAMPLES / "LiquidityInterleave.scope.json"
PROJECTS = ("MarketShared", "MarketGuided")


def selection():
    """Choose competitors exclusively from the first experiment."""
    with (FRONTIER / "frontier.tsv").open() as f:
        table = list(csv.DictReader(f, delimiter="\t"))
    rows = [row for row in table if row["compilers"] == "all"]
    for compiler in ("solc/solc", "lithe/lithe"):
        candidates = [r for r in table if r["compilers"] == compiler]
        for goal in ("total", "calls"):
            rows.append(min(candidates, key=lambda r: int(r[goal])))
    return {row["pair"]: (row["client"], row["token"]) for row in rows}


def exercise(rpc, paths, abis):
    """Derive calls and observations from a separate balance and allowance model."""
    f = TokenChain(rpc)
    f.base["gas"] = hex(2_000_000)
    owner, alice, creator, delegate = rpc.call("eth_accounts")[:4]
    pool = market.next_creation(rpc, creator)
    capacity = 400_127
    assets = x, y, lp = tuple(f.dsl_token(paths[1], n) for n in (market.SUPPLY, market.SUPPLY, capacity))
    supply = {x: market.SUPPLY, y: market.SUPPLY, lp: capacity}
    wallet = {user: dict.fromkeys(assets, 0) for user in (alice, pool, delegate)}
    wallet[owner] = supply.copy()
    reserve = wallet[pool]
    grants = {(a, u, pool): 0 for a in assets for u in (owner, alice)}
    grants[lp, alice, owner] = 0
    issued = 0
    tags = {e["name"]: rpc.keccak(pm.signature(e).encode())[:10]
            for abi in abis for e in abi if e["type"] == "function"}
    topic = {e: rpc.keccak((e+"(address,address,uint256)").encode()) for e in ("Approval", "Transfer")}

    def data(name, *args):
        return tags[name]+encode(args)

    def event(a, src, dst, amount, name="Transfer"):
        return dict(address=a, topics=[topic[name], "0x"+word(src), "0x"+word(dst)], data="0x"+word(amount))

    def state(label):
        assert issued + reserve[lp] == capacity
        reads = [(pool, data("totalShares"), issued)]
        for a in assets:
            assert sum(row[a] for row in wallet.values()) == supply[a]
            reads.append((a, data("totalSupply"), supply[a]))
            reads.extend((a, data("balanceOf", u), row[a]) for u, row in wallet.items())
        reads.extend((a, data("allowance", u, v), n) for (a, u, v), n in grants.items())
        rpc.check([("eth_call", [{"to": a, "data": q}, "latest"], "0x"+word(n))
                   for a, q, n in reads], label)

    def approve(a, u, v, n):
        assert not f.send(u, a, data("approve", v, n), reply=market.TRUE,
                          logs=[event(a, u, v, n, "Approval")])
        grants[a, u, v] = n

    def move(caller, a, src, dst, n):
        assert wallet[src][a] >= n > 0
        if caller != src:
            key = a, src, caller
            assert grants[key] >= n
            if grants[key] != market.MAX:
                grants[key] -= n
        wallet[src][a] -= n
        wallet[dst][a] += n

    def direct(caller, a, src, dst, n):
        q = data("transfer", dst, n) if caller == src else data("transferFrom", src, dst, n)
        assert not f.send(caller, a, q, reply=market.TRUE, logs=[event(a, src, dst, n)])
        move(caller, a, src, dst, n)

    def read(a, value):
        return "STATICCALL", pool, a, data("balanceOf", pool), "0x"+word(value)

    def call(u, method, args, reads, moves=(), *, answer=None, refused=False):
        nonlocal issued
        # Every expected child is checked, including a successful debit inside a rollback.
        children = list(reads)
        transfers = []
        for a, n in moves:
            if n > 0:
                transfers.append((a, u, pool, n))
                children.append(("CALL", pool, a, data("transferFrom", u, pool, n), market.TRUE))
                if method in ("sellX", "sellY"):
                    children.append(read(a, reserve[a]+n))
            else:
                transfers.append((a, pool, u, -n))
                children.append(("CALL", pool, a, data("transfer", u, -n), market.TRUE))
        logs = [] if refused else [event(*transfer) for transfer in transfers]
        reply = "0x" if answer is None else "0x"+word(answer)
        frames = f.send(u, pool, data(method, *args), ok=not refused, reply=reply, logs=logs)
        for frame, expected in zip(frames, children, strict=True):
            assert not check_call(frame, *expected)
        if not refused:
            for a, src, dst, n in transfers:
                move(pool, a, src, dst, n)
                if a == lp:
                    issued += n if src == pool else -n
        state((method, args))

    def liquidity(u, n):
        if n > 0:
            name = "addLiquidity"
            dx, dy = (-(-n*reserve[a] // issued) for a in (x, y))
            changes = [(x, dx), (y, dy), (lp, -n)]
        else:
            name = "removeLiquidity"
            dx, dy = (-n*reserve[a] // issued for a in (x, y))
            changes = [(lp, -n), (x, -dx), (y, -dy)]
        call(u, name, (abs(n), dx, dy), [read(x, reserve[x]), read(y, reserve[y])], changes)

    for a in (x, y):
        direct(owner, a, owner, alice, 225_001)
        approve(a, owner, pool, 800_009)
        approve(a, alice, pool, 420_001)
    direct(owner, lp, owner, pool, capacity)
    approve(lp, owner, pool, market.MAX)
    approve(lp, alice, pool, 90_011)
    approve(lp, owner, alice, 17)
    init, runtime = pm.code(paths[0])
    assert market.create(rpc, creator, runtime, init+bytes.fromhex(encode(assets)), gas=2_000_000) == pool
    state("activated")
    for u, v in ((owner, alice), (alice, owner)):
        assert not f.send(owner, lp, data("allowance", u, v), reply="0x"+word(grants[lp, u, v]))

    ax, ay = 303_113, 184_007
    call(owner, "seed", (ax, ay), [read(lp, capacity),
         ("STATICCALL", pool, lp, data("totalSupply"), "0x"+word(capacity))], [(x, ax), (y, ay), (lp, -ax)])
    liquidity(alice, 47_117)
    for i in range(30):
        if i == 8:
            liquidity(alice, -8_913)
        if i == 13:
            liquidity(owner, 9_123)
        if i == 15:
            approve(x, alice, delegate, 311)
            state("delegated approval")
            direct(delegate, x, alice, pool, 307)
            state("direct reserve increase")
        if i == 18:
            liquidity(owner, -3_511)
        u = (owner, alice)[i % 2]
        a, b, side, other = (x, y, "X", "Y") if i % 5 < 2 else (y, x, "Y", "X")
        n = 341 + 7_919*(i+1) % 12_011
        out = market.payout(reserve[a], reserve[b], n, 997)
        opposite = market.payout(reserve[b], reserve[a], n+613, 997)
        assert 0 < out < reserve[b] and 0 < opposite < reserve[a]
        reads = [read(a, reserve[a]), read(b, reserve[b])]
        call(u, "quote"+other, (n+613,), reads[::-1], answer=opposite)
        call(u, "quote"+side, (n,), reads, answer=out)
        if i in (7, 21):
            call(u, "sell"+side, (n, out+1), reads, [(a, n)], refused=True)
        before = reserve[x]*reserve[y]
        call(u, "sell"+side, (n, out), reads, [(a, n), (b, -out)])
        assert reserve[x]*reserve[y] >= before
    for u in (alice, owner):
        liquidity(u, -wallet[u][lp])
    assert issued == reserve[x] == reserve[y] == 0


def check_keys(traced):
    # The approved key domain is fixed, amounts and calldata need not coincide.
    keys = set()
    for sender, value, raw in pm.fixed_pair_scope.read(SCOPE):
        assert value == 0
        sig = traced.tags["0x"+raw[:4].hex()].split("(")[0]
        x, y = int.from_bytes(raw[4:36], "big"), int.from_bytes(raw[36:68], "big")
        keys.add({"approve": (sender, x), "transferFrom": (x, sender), "allowance": (x, y)}[sig])
    assert len(keys) == 5 and keys == traced.rows[traced.provider].keys()


def replay(paths, abis, addresses):
    with pm.chain.anvil() as rpc:
        pm.check_gas_schedule(rpc)
        h = pm.History(rpc, paths, abis)
        traced = pm.ScopeTrace(h, *paths, "LiquidityMarket", "LiquidityInterleave", False, direct_pulls=True)
        exercise(traced, paths, abis)
        assert {role: addr for addr, role in h.roles.items()} == addresses
        check_keys(traced)
        return h


def measure(shared, guided):
    choices = selection()
    old = json.loads((pm.OUT / "guided/inputs.json").read_bytes())
    frontier = json.loads((FRONTIER / "inputs.json").read_bytes())
    versions = pm.toolchain.activate()
    assert old["versions"] == versions == frontier["versions"]
    fit = pm.fixed_project.read(pm.EXAMPLES / "MarketGuided.json").history
    assert fit.digest == frontier["historySHA256"]
    left, abis, previous = pm.project("MarketShared", shared)
    right, other, info = pm.project("MarketGuided", guided)
    assert abis == other and previous == old["projects"]["MarketShared"] and info == old["projects"]["MarketGuided"]
    assert info["history"]["sha256"] == fit.digest
    assert b"Batch.PairScope.Contains " in (guided / "Linked.lean").read_bytes()
    files = ["MarketShared.json", "MarketGuided.json", "LiquidityMarket.peers.rules", SCOPE.name,
             "LiquidityMarket.lean", "Token.lean"]
    sources = {"project": {name: pm.digest((pm.EXAMPLES / name).read_bytes()) for name in files}}
    metadata = dict(versions=versions, hardfork="Cancun", sources=sources, images={},
                    training=fit.report(), selectionSHA256=pm.digest((FRONTIER / "frontier.tsv").read_bytes()))
    columns = {}
    summary = [["image", "client", "token", *pm.GROUPS, "deploy", "calls", "total"]]
    base = None

    def compare(name, paths, settings):
        nonlocal base
        images = {k: pm.fingerprints(pm.code(path)) for k, path in zip(pm.PARTS, paths, strict=True)}
        if name in PROJECTS:
            assert images == old["images"][name]
        else:
            for part, key in zip(pm.PARTS, name.split("-"), strict=True):
                assert images[part] == {k: frontier["images"][key][k] for k in ("creation", "runtime")}
        metadata["images"][name] = images
        h = replay(paths, abis, fit.addresses)
        if base is None:
            base = h
        else:
            for expected, actual in zip(base.steps, h.steps, strict=True):
                assert expected == actual, (name, expected, actual)
            assert base.reads == h.reads, name
        totals = dict.fromkeys(pm.GROUPS, 0)
        for step, gas in zip(h.steps, h.gas, strict=True):
            totals[step["group"]] += gas
        summary.append([name, *settings, *totals.values(), totals["deployToken"]+totals["deployMarket"],
                        totals["direct"]+totals["market"], sum(h.gas)])
        columns[name] = h.gas

    compare("MarketShared", left, ("fixed/shared", "fixed/compact"))
    compare("MarketGuided", right, ("fixed/guided", "fixed/guided"))
    variants = pm.references(left, abis, choices.values(), sources)
    with TemporaryDirectory() as tmp:
        paths = tuple(Path(tmp) / part for part in pm.PARTS)
        for path in paths:
            path.mkdir()
        for name, settings in choices.items():
            for key, variants_by_name, path in zip(settings, variants, paths, strict=True):
                for kind, blob in zip(("creation", "runtime"), variants_by_name[key], strict=True):
                    (path / (kind+".hex")).write_text(blob.hex())
            compare(name, paths, settings)
        history = "".join(json.dumps(s, sort_keys=True, separators=(",", ":"))+"\n" for s in base.steps)
        source = Path(tmp) / "history.jsonl"
        source.write_text(history)
        test = pm.fixed_project.fixed_project_history.read(source, "market", pm.ROLES[:3], [1]*3)
        assert test.addresses == fit.addresses and test.digest != fit.digest
        metadata["holdout"] = test.report()
    metadata["stateChecks"] = dict(count=len(base.reads), sha256=pm.digest(json.dumps(
        base.reads, sort_keys=True, separators=(",", ":")).encode()))
    keys = ("index", "group", "role", "method", "ok")
    rows = [[*keys, "children", "logs", *columns]]
    for step, gas in zip(base.steps, zip(*columns.values(), strict=True), strict=True):
        rows.append([*(step[key] for key in keys), len(step["children"]), len(step["logs"]), *gas])
    return {"settings.tsv": pm.tsv(summary), "gas.tsv": pm.tsv(rows),
            "history.jsonl": history, "inputs.json": json.dumps(metadata, indent=2, sort_keys=True)+"\n"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("shared", type=Path)
    parser.add_argument("guided", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    if not __debug__:
        parser.error("assertions must be enabled")
    args = parser.parse_args()
    tables = measure(args.shared, args.guided)
    print(tables["settings.tsv"], end="")
    for name, text in tables.items():
        if args.write:
            OUT.mkdir(parents=True, exist_ok=True)
            (OUT / name).write_text(text)
        if args.check:
            assert (OUT / name).read_bytes() == text.encode(), f"{name} differs"


if __name__ == "__main__":
    main()

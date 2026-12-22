"""Exercise public receipt options from outside the checkout, with optional full Lean replay."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from protocol_package import ROOT, replay, snapshot_trace
from test_hence_gas import hence

RESULTS = ROOT / "bench/results"
MARKET = RESULTS / "v1-market/replay"
POOL = RESULTS / "three_pool"
SOURCE = ROOT / "examples/historical"
THREE = ROOT / "Hence/DSL/ThreePool"


def flags(work):
    out = work / "bad"
    args = ("build", SOURCE, out, "--engine")
    hence(work, *args, "market", "--compare", reject="--compare requires")
    hence(work, *args, "market", "--trust", "z3", reject="kernel replay only")
    for engine in ("fixed", "three-pool"):
        hence(work, *args, engine, "--replay", POOL, reject="--replay requires")
    for engine in ("market", "market-slices", "three-pool-linked"):
        hence(work, *args, engine, "--replay", POOL, reject="requires --trust native")
        hence(work, "verify", SOURCE, out, "--engine", engine, "--trust", "z3", "--replay", POOL,
            reject="requires --trust native")
    hence(work, *args, "three-pool-linked", "--trust", "native", "--replay", POOL,
        "--compare", reject="--compare requires")
    requests = work / "calls.json"
    requests.write_text('[{"output":"0x"}]')
    hence(work, "build", THREE, out, "--engine", "three-pool-linked", "--trust", "native",
        "--requests", requests, reject="--requests requires")
    hence(work, *args, "market-slices", "--requests", requests, "--replay", MARKET, reject="--requests requires")
    hence(work, *args, "market", "--trust", "native", "--requests", requests, reject="--requests requires --replay")
    hence(work, *args, "market", "--trust", "native", "--replay", MARKET, "--requests", requests,
        reject="--requests expects only")
    hence(work, "build", THREE, out, "--engine", "three-pool-linked", "--trust", "native", "--replay", POOL,
        "--requests", requests, reject="--requests expects only")
    for action in ("build", "verify"):
        factory = (action, SOURCE, out, "--engine", "market-factory", "--trust", "native")
        hence(work, *factory, "--cover", reject="--cover requires --requests JSON")
        hence(work, *factory, "--history", requests, "--requests", requests,
              reject="choose either --history or --requests")
        fixed = (action, ROOT / "examples/fixed/Token.lean", out, "--engine", "fixed", "--requests", requests)
        hence(work, *fixed, "--trust", "native", reject="--requests requires --gas")
        for policy in ((), ("--trust", "z3"), ("--trust", "cvc5")):
            hence(work, *fixed, "--gas", *policy, reject="--requests requires --trust native")
        for name in ("Schedule", "Amounts"):
            hence(work, action, ROOT / f"examples/fixed/{name}.lean", out, "--engine", "fixed",
                "--requests", requests, "--gas", "--trust", "native", reject="--requests does not support shared kernels")
        hence(work, action, SOURCE, out, "--engine", "auto", "--gas", "--trust", "native",
            "--requests", requests, reject="--requests requires")
    # Freeze only inputs belonging to the selected policy. A directory without
    # V1 is sufficient for plain replay, but must fail if comparison is required.
    folder = snapshot_trace("market", MARKET, work / "detached", False)
    assert not (folder / "v1").exists() and not (folder / "operations.tsv").exists()
    cmd = (*args, "market", "--trust", "native", "--replay", folder)
    hence(work, *cmd, "--compare", reject="Expected a regular file")
    (folder / "registry.runtime.hex").write_bytes(b"0x00\n")
    hence(work, *cmd, reject="history image differs")
    (folder / "gas.tsv").unlink()
    (folder / "gas.tsv").symlink_to(MARKET / "gas.tsv")
    hence(work, *cmd, reject="Expected a regular file")
    assert not out.exists()


def manifests(work):
    from unittest import TestCase
    import verify_three_pool as pool

    files = {name: (POOL / ("pool." + name)).read_bytes() for name in pool.IMAGES}
    peers = tuple(pool.peer_image(ROOT / "backend" / (name + ".runtime.hex"))
                  for name in ("curve_lp", "token"))
    reject = TestCase().assertRaisesRegex
    for receipts in (POOL, POOL / "access"):
        trace = snapshot_trace("three-pool-linked", receipts, work / receipts.name, False)
        history = pool.receipts(trace)
        path = trace / "inputs.json"
        data = json.loads(path.read_bytes())
        pool.check_manifest(trace, history, files, peers)
        with reject(ValueError, "history image differs"):
            pool.check_manifest(trace, history, files, peers[::-1])
        for name in pool.IMAGES:
            code = files[name]
            altered = code[:-3] + (b"00" if code[-3:-1] != b"00" else b"01") + b"\n"
            with reject(ValueError, "history image differs"):
                pool.check_manifest(trace, history, {**files, name: altered}, peers)
        for change in ({"indices": {}}, {"deployOrder": data["deployOrder"][::-1]},
                       {"history": {**data["history"], "gasUsed": 0}}, {"hardfork": "Berlin"}):
            path.write_text(json.dumps({**data, **change}))
            with reject(ValueError, "receipt manifest differs"):
                pool.check_manifest(trace, history, files, peers)
        path.unlink()
        pool.check_manifest(trace, history, files, peers)
        path.symlink_to(receipts / "inputs.json")
        with reject(ValueError, "Expected a regular file"):
            snapshot_trace("three-pool-linked", trace, work / "symlink", False)


def specialization(work):
    """The inner command must receive the frozen history, even on a cache hit."""
    import pool_workspace as ws
    import verify_three_pool as pool

    def sources(root, package, *, market):
        assert not market
        (root / ws.SOURCE).mkdir(parents=True)
        (root / ws.SOURCE / pool.RATE).write_bytes((THREE / pool.RATE).read_bytes())

    detached = snapshot_trace("three-pool-linked", POOL, work / "pool", False)
    # Parse before mocking subprocess.run, which Lean itself needs.
    configs = {raw: pool.parse_config(raw) for raw in
               ((folder / pool.RATE).read_bytes() for folder in (SOURCE, THREE))}
    assert [config[:2] for config in configs.values()] == [(301, 800), (3, 8)]
    with (patch.object(ws, "ROOT", work), patch.object(ws, "_sources", sources),
          patch.object(ws, "_seed", return_value=True),
          patch.object(pool, "parse_config", side_effect=configs.__getitem__),
          patch.object(ws.subprocess, "run") as invoke):
        invoke.return_value.returncode = 0
        invoke.return_value.stdout = "{}"
        replay("three-pool-linked", SOURCE, work / "package", True, gas=True, trace=detached)
        inner = invoke.call_args.args[0]
        assert inner[-5:] == ["--trust", "native", "--gas", "--replay", detached.absolute()]
        requests = work / "frozen.json"
        replay("three-pool-linked", SOURCE, work / "package", True, trace=detached, requests=requests)
        inner = invoke.call_args.args[0]
        assert inner[-4:] == ["--replay", detached.absolute(), "--requests", requests.absolute()]


def check(report, folder, market, compare):
    assert report["sha256"] == {p.name: sha256(p.read_bytes()).hexdigest() for p in folder.iterdir()}
    trust, replay = report["trust"], report["replay"]
    assert trust["policy"] == "native"
    assert {row["provider"] for row in trust["additional"]} == {"native_decide"}
    assert trust["sourceProofSHA256"] == replay["certificateSHA256"]
    suffix = report["suffixIndependence"]
    assert suffix["theorem"] == ("IR.GatedService.TailIndependent" if market
                                 else "IR.FixedEntry.TailIndependent")
    assert "equalFrameGas" in suffix["requires"] and "receive" in suffix["excludes"]
    checker = "ServiceReplay.staticCheck" if report["scope"] == "market-linked-slices" else "Tail.Graph.all"
    assert sum(checker in row["claim"] for row in trust["additional"]) == 1
    assert len(bytes.fromhex(replay["certificateSHA256"])) == 32
    assert (replay["transactions"], replay["nested"], replay["gasUsed"]) == (
        (173, 190, 8162608) if market else (64, 47, 6117185))
    if market:
        network = replay["serviceNetwork"]
        assert replay["tokenModel"] == dict(
            check="ServiceTrace.withLeaves", model="DSL.Examples.Token", instances=["tokenA", "tokenB"],
            scope="supplied trace only, direct and nested, sampled and written slots")
        assert network["roots"] == ["poolA", "poolB"] and network["deployments"] == 5
        assert "safeVisits" in network["interleaved"]["sufficientForStability"]
        assert any(".networkDelivery." in row["name"] for row in trust["additional"])
    if report["scope"] == "market-linked-slices":
        assert network["interleaved"]["slotPolicy"]["theorem"] == "Market.Replay.RootSlotAudits"
        policy = network["interleaved"]["projection"]
        assert policy["theorem"] == "Market.Replay.Automatic" and policy["inputs"] == 168
        assert {"FrameReplay.validates", "TokenPeers.deployed"} <= set(policy["checked"])
        assert policy["transactionFees"] and policy["closingBalances"]
        assert any("workload" in row["claim"] for row in trust["additional"])
        assert "ServiceReplay.FundedHistory" in network["interleaved"]["auditGuarantees"]
        assert "dependencies shares base" in replay["serviceModel"]
        assert any("checkedService" in row["claim"] for row in trust["additional"])
    elif market:
        assert report["scope"] == "Market.ModelDelivery"
        assert any("ServiceTrace.withLeaves" in row["claim"] for row in trust["additional"])
        assert replay["serviceModel"] == "DSL.Exchange.Full.program"
    else:
        assert replay["lpModel"] == dict(
            check="LeafReplay.firstDivergence", model="DSL.CurveLP.program", methods=13,
            scope="supplied trace only, direct and nested, sampled and written slots",
            excluded=["set_name"])
        assert replay["tokenModel"] == dict(
            check="LeafReplay.firstDivergence", model="DSL.Examples.Token", instances=["coin0", "coin1", "coin2"],
            scope="supplied trace only, direct and nested, sampled and written slots")
        assert replay["journals"]["inputs"]["tokenInstances"] == replay["tokenModel"]["instances"]
        assert replay["journals"]["inputs"]["localHistory"]["theorem"] == "JournalReplay.LocalHistory"
        assert replay["journals"]["theorem"] == "ProjectReplay.NetworkFromActivation"
        assert replay["journals"]["selectors"] == "all" and replay["journals"]["model"] == "pool"
        assert replay["journals"]["contracts"] == ["pool", "lp", "coin0", "coin1", "coin2"]
        assert "FixedNetwork.Path" in replay["journals"]["result"]
        assert replay["journals"]["books"] == dict(
            theorem="ProjectReplay.BooksFromActivation", tokens=["coin0", "coin1", "coin2"],
            keys="direct and nested frames of each journal", requires="Token.separated")
        assert replay["activation"] == dict(theorem="ProjectReplay.FromActivation", transaction=5,
                                             address=replay["addresses"]["pool"],
                                             calls="arbitrary direct invocations",
                                             accounting="represented peer states and separated token keys",
                                             interleaved=dict(
                                                 theorem="ProjectReplay.MixedFromActivation",
                                                 coins=["coin0", "coin1", "coin2"],
                                                 lp="ABI selectors except set_name",
                                                 result="exact client storage and DSL history",
                                                 accounting="ProjectReplay.TokenAccounting",
                                                 scope="sampled coin balances and allowances or checked extension",
                                                 lpAccounting=dict(
                                                     theorem="ProjectReplay.ProfileAccounting",
                                                     methods=["totalSupply", "mint", "burnFrom",
                                                              "balanceOf", "allowance", "transfer", "minter",
                                                              "decimals", "set_minter", "name", "symbol"],
                                                     scope="any represented boundary followed by covered "
                                                           "direct and nested LP inputs",
                                                     initialized=dict(
                                                         theorem="ProjectReplay.Initialized",
                                                         starts=[dict(transaction=5,
                                                                      issuer="0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266"),
                                                                 dict(transaction=6, issuer=replay["addresses"]["pool"])],
                                                         scope="all balances and allowances, covered "
                                                               "direct and nested LP inputs"),
                                                     writable=dict(
                                                         methods=["totalSupply", "mint", "burnFrom", "balanceOf",
                                                                  "allowance", "transfer", "approve", "transferFrom",
                                                                  "minter", "decimals", "set_minter", "name", "symbol"],
                                                         scope="any checked LP key set, covered "
                                                               "direct and nested LP inputs",
                                                         initialized=True, sampledAfter=5, sampledVisits=14,
                                                         keys="Leaf.Ledger.collect", separation="Leaf.Ledger.separated",
                                                         selectors="exactly LeafReplay.tags"),
                                                     sampledAfter=6, sampledVisits=13)))
        for check_name in ("ProjectReplay.activation", "ProjectReplay.access", "ProjectReplay.validated", "ProjectReplay.checkBooks",
                           "ProjectReplay.seeds", "LeafReplay.firstDivergence", "ProjectReplay.installed", "lpCatalog.covers",
                           "Ledger.separated", "lpSelectors", "lpFrames"):
            assert any(check_name in row["claim"] for row in trust["additional"])
        for i in range(2):
            assert sum("ProjectReplay.Shield.check" in row["claim"] and
                       f"Request.setup{i}" in row["claim"] and f"Request.issuer{i}" in row["claim"]
                       for row in trust["additional"]) == 1
    if compare:
        assert replay["comparison"] == dict(deploy=dict(count=5, marketGas=2038253, v1Gas=6021779),
                                            calls=dict(count=167, marketGas=6103077, v1Gas=6492775),
                                            regressions=[42, 43], differences=[173])
    else:
        assert "comparison" not in replay


def reject_unscoped_writes(folder):
    """The verified read-only allowance catalog cannot certify arbitrary allowance writes."""
    import verify_three_pool as pool

    names = ("curve_lp.runtime.hex", "token.runtime.hex")
    files = pool.load(THREE, folder, extra=names)
    peers = tuple(pool.decode_peer(files[name], name) for name in names)
    with patch.object(pool, "LP_METHODS", pool.LP_WRITABLE):
        try:
            pool.replay(files, peers=peers, native_images=True, history=pool.receipts(POOL))
        except SystemExit as exc:
            message = str(exc)
            assert "native_decide" in message and "lpCatalog" in message, message
        else:
            raise AssertionError("Unscoped catalog accepted allowance writes")


def run(work, engine):
    market = engine in ("market", "market-slices")
    folder = work / engine
    source, history = (SOURCE, MARKET) if market else (THREE, POOL)
    if engine == "market-slices":
        import verify_market
        from test_hence_market import edits, move_transitions

        original = verify_market.read(SOURCE, verify_market.SOURCES)
        source = work / "edited"
        source.mkdir()
        for name, content in edits(original).items():
            (source / name).write_bytes(content)
        hence(work, "build", source, folder, "--engine", engine, "--trust", "native",
            "--replay", history, reject="history image differs")
        assert not folder.exists()
        for name, content in move_transitions(original).items():
            (source / name).write_bytes(content)
    args = (source, folder, "--engine", engine, "--trust", "native", "--replay", history)
    comparison = ("--compare",) if market else ()
    built = hence(work, "build", *args, *comparison)
    check(built, folder, market, market)
    # The optional evaluator must preserve every field of the public report.
    with patch.dict(os.environ, HENCE_NATIVE_REPLAY="0"):
        verified = hence(work, "verify", *args, *comparison)
    assert verified == built
    if market:
        plain = hence(work, "verify", *args)
        check(plain, folder, True, False)
        assert plain["replay"]["certificateSHA256"] != built["replay"]["certificateSHA256"]
    else:
        reject_unscoped_writes(folder)
    # Alter the selected image while keeping an intact ABI, source and history.
    (folder / ("runtime.hex" if market else "curve_lp.runtime.hex")).write_bytes(b"0x00\n")
    refusal = {"market-slices": "images differ from recompilation",
               "market": "history image differs", "three-pool-linked": "history image differs"}
    hence(work, "verify", *args, *comparison, reject=refusal[engine])
    print(f"Replayed {engine} and rejected an altered runtime", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--round-trip", choices=("market", "market-slices", "three-pool-linked"), action="append", default=[])
    options = parser.parse_args()
    with TemporaryDirectory() as tmp:
        manifests(Path(tmp))
        flags(Path(tmp))
        specialization(Path(tmp))
        print("Receipt options, trace selection and image checks passed", flush=True)
        for name in options.round_trip:
            run(Path(tmp), name)

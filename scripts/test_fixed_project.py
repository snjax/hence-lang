"""Exercise the manifest path and optionally replay the complete joint certificate."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

import fixed_project as project

ROOT = project.views.fixed.ROOT
EXAMPLES = ROOT / "examples/fixed"
MARKET = EXAMPLES / "Market.json"
CHECKS = EXAMPLES / "MarketChecks.json"
GUIDED = EXAMPLES / "MarketGuided.json"
REPLAY = EXAMPLES / "MarketReplay.json"
POOL = EXAMPLES / "Pool.json"


class TestProject(unittest.TestCase):
    def test_skip_unlimited_profile(self):
        for key in ("client", "providers"):
            self.assertEqual(project.profiles({key: {"skipUnlimited": True}}),
                             {key: {"skip_unlimited": True}})
            with self.assertRaisesRegex(ValueError, "boolean"):
                project.profiles({key: {"skipUnlimited": 1}})
        with TemporaryDirectory() as tmp:
            source = Path(tmp) / "project.json"

            def manifest(example):
                spec = {k: str(EXAMPLES / v) for k, v in json.loads(example.read_text()).items()}
                hints = {"client": {"skipUnlimited": True, "callWeights": {"transferFrom": 1040}}}
                source.write_text(json.dumps(dict(spec, optimization=hints)))
                return project.read(source)

            with self.assertRaisesRegex(ValueError, "client.skipUnlimited requires pair storage"):
                manifest(MARKET)
            plan = manifest(POOL)
            options = project.generation_options(plan, 0, {})
            self.assertEqual(options, dict(skip_unlimited=True, call_weights={"transferFrom": 1040}))
            self.assertEqual(project.generation_options(plan, 1, {}), {})
            from test_fixed_move_layout import catalogue
            build = project.views.fixed_update_image.compile_runtime
            client = catalogue()
            image = build(**client, **options)
            self.assertTrue(image.guarded)
            self.assertIn(bytes.fromhex("805480600101"), image.code)
            self.assertEqual(build(**client, match_code=image.code), image)

    def test_memory_profile(self):
        for guided in (True, False):
            expected = project.automatic_profiles(guided, guard=True)
            self.assertNotIn("size_keys", expected["providers"])
            expected["providers"]["size_keys"] = True
            self.assertEqual(project.automatic_profiles(guided, memory=True), expected)
        self.assertEqual(project.profiles({"providers": {"sizeKeys": True}}),
                         {"providers": {"size_keys": True}})
        spec = {k: str(EXAMPLES / v) for k, v in json.loads(MARKET.read_text()).items()}
        with TemporaryDirectory() as tmp:
            source = Path(tmp) / "project.json"
            source.write_text(json.dumps(dict(spec, optimization="auto-memory")))
            self.assertEqual(project.read(source).profiles, project.automatic_profiles(False, memory=True))
        with self.assertRaisesRegex(ValueError, "boolean"):
            project.profiles({"providers": {"sizeKeys": 1}})
        with self.assertRaisesRegex(ValueError, "unsupported client"):
            project.profiles({"client": {"sizeKeys": True}})

    def test_guard_profile(self):
        plan = project.read(EXAMPLES / "MarketGuard.json")
        self.assertTrue(plan.guided)
        expected = project.automatic_profiles(True, entry=True)
        self.assertNotIn("guard_args", expected["client"])
        expected["client"].update(guard_args=True)
        self.assertEqual(plan.profiles, expected)
        topic = project.read(EXAMPLES / "MarketGuardTopic.json")
        self.assertTrue(topic.guided)
        expected = project.automatic_profiles(True, compact=True)
        expected["providers"]["early_topic"] = True
        expected["client"]["guard_args"] = True
        self.assertEqual(topic.profiles, expected)
        self.assertEqual(project.profiles({"client": {"guardArgs": True}}), {"client": {"guard_args": True}})
        with self.assertRaisesRegex(ValueError, "boolean"):
            project.profiles({"client": {"guardArgs": 1}})
        with self.assertRaisesRegex(ValueError, "providers"):
            project.profiles({"providers": {"guardArgs": True}})

    def test_entry_profile(self):
        plan = project.read(EXAMPLES / "MarketEntry.json")
        self.assertTrue(plan.guided)
        self.assertEqual(plan.profiles, project.automatic_profiles(True, entry=True))
        expected = project.automatic_profiles(True, compact=True)
        expected["client"].update(minimax_dispatch=True, price_headers=True)
        expected["providers"].update(early_topic=True, price_headers=True)
        self.assertEqual(expected, plan.profiles)
        for part in ("client", "providers"):
            self.assertEqual(project.profiles({part: {"priceHeaders": True}}), {part: {"price_headers": True}})
            with self.assertRaisesRegex(ValueError, "boolean"):
                project.profiles({part: {"priceHeaders": 1}})

    def test_topic_profile(self):
        plan = project.read(EXAMPLES / "MarketTopic.json")
        expected = project.automatic_profiles(True, compact=True)
        self.assertNotIn("early_topic", expected["providers"])
        expected["providers"]["early_topic"] = True
        self.assertEqual(expected, plan.profiles)
        self.assertTrue(plan.guided)
        with self.assertRaisesRegex(ValueError, "earlyTopic requires"):
            project.profiles({"providers": {"earlyTopic": True}})
        with self.assertRaisesRegex(ValueError, "unsupported client"):
            project.profiles({"client": {"earlyTopic": True}})

    def test_auto_profile(self):
        for name in ("Market", "Pool"):
            plan = project.read(EXAMPLES / (name + "Auto.json"))
            self.assertTrue(plan.guided)
            self.assertEqual(plan.profiles, project.automatic_profiles(True))
            self.assertTrue(plan.profiles["client"]["share_reads"])
            self.assertTrue(plan.profiles["client"]["retire_formula"])
            self.assertTrue(plan.profiles["client"]["borrow_targets"])
            self.assertTrue(plan.profiles["providers"]["place_getters"])
            self.assertNotIn("share_reads", plan.profiles["providers"])
            self.assertNotIn("guarded", plan.profiles["client"])
            self.assertFalse(plan.profiles["providers"]["guarded"])
            self.assertIsNotNone(plan.peer_requests)
            forecasts = {}
            for i in range(2):
                options = project.generation_options(plan, i, forecasts)
                options["workload"]({})
                self.assertNotIn("expected_calls", options)
                self.assertEqual(sum(forecasts[i]["call_weights"].values()), len(plan.history.requests[i]))
        spec = json.loads(MARKET.read_bytes())
        for key, value in spec.items():
            spec[key] = str(EXAMPLES / value)
        with TemporaryDirectory() as tmp:
            source = Path(tmp) / "project.json"
            source.write_text(json.dumps(dict(spec, optimization="auto")))
            plan = project.read(source)
            self.assertFalse(plan.guided)
            self.assertEqual(project.generation_options(plan, 0, {})["expected_calls"], 0)
            source.write_text(json.dumps(dict(spec, optimization="automatic")))
            with self.assertRaises(ValueError):
                project.read(source)

    def test_compact_profile(self):
        for name in ("Market", "Pool"):
            original = project.read(EXAMPLES / (name + "Auto.json"))
            plan = project.read(EXAMPLES / (name + "LeanOps.json"))
            self.assertEqual(plan.history.requests, original.history.requests)
            self.assertEqual(plan.profiles, project.automatic_profiles(True, compact=True))
            self.assertEqual(plan.profiles["providers"], original.profiles["providers"])
            self.assertEqual(plan.profiles["client"], original.profiles["client"] | {"compact_sequences": True})
        self.assertEqual(project.profiles({"client": {"compactSequences": True}}), {"client": {"compact_sequences": True}})
        for hints in ({"providers": {"compactSequences": True}}, {"client": {"compactSequences": 1}}):
            with self.assertRaises(ValueError):
                project.profiles(hints)

    def test_cost_profile(self):
        with TemporaryDirectory() as tmp:
            source = Path(tmp) / "project.json"

            def manifest(example, **options):
                spec = {k: str(EXAMPLES / v) for k, v in json.loads(example.read_bytes()).items()}
                if "history" in options:
                    del spec["clientScope"], spec["peerScope"]
                source.write_text(json.dumps(dict(spec, optimization="auto-cost", **options)))
                return project.read(source)

            for example in (POOL, MARKET):
                plan = manifest(example)
                expected = project.automatic_profiles(False, latest=True, paired_client=example == POOL)
                self.assertTrue(expected["client"]["minimax_dispatch"])
                expected["client"]["minimax_dispatch"] = False
                if example == POOL:
                    expected["client"]["stack_windows"] = True
                self.assertEqual(plan.profiles, expected)
            for invalid in ([], {}, {"token": 1}, {"client": -1}, {"providers": True}, {"client": 1.5}):
                with self.assertRaisesRegex(ValueError, "expectedCalls"):
                    manifest(POOL, expectedCalls=invalid)
            spec = json.loads(source.read_text())
            spec.update(optimization="auto-latest", expectedCalls={"client": 1})
            source.write_text(json.dumps(spec))
            with self.assertRaisesRegex(ValueError, "requires optimization=auto-cost"):
                project.read(source)

            pool = ROOT / "bench/results/project_pool"
            # The held-out workload expands coverage, never the training weights.
            history = dict(file=str(pool / "history.jsonl"), clientRole="pool", replay=[
                dict(gas=str(pool / "compact/gas.tsv"), column="PoolLeanOps"),
                dict(file=str(pool / "holdout/history.jsonl"), gas=str(pool / "holdout/gas.tsv"),
                     column="PoolLeanOps")])
            for counts in ({}, {"client": 0}, {"providers": 200}, {"client": 8000, "providers": 19}):
                config = {"expectedCalls": counts} if counts else {}
                plan = manifest(POOL, history=history, **config)
                self.assertTrue(plan.guided)
                forecasts = {}
                for i, role in enumerate(("client", "providers")):
                    opts = project.generation_options(plan, i, forecasts)
                    self.assertNotIn("expected_calls", opts)
                    data = opts["workload"]({})
                    self.assertEqual(data["expected_calls"], counts.get(role, (57, 37)[i]))
                    self.assertEqual(sum(data["call_weights"].values()), (57, 73)[i])
                    self.assertEqual(data, forecasts[i])
                    scope = plan.peer_requests if i else plan.requests
                    union = {q for rec in plan.history.replays for q in rec.workload.requests[i]}
                    self.assertGreater(len(union), len(set(plan.history.requests[i])))
                    self.assertEqual(set(scope), union)

    def test_cost_horizon(self):
        from backend import fixed_dispatch
        from test_fixed_dispatch import getters

        spec = {k: str(EXAMPLES / v) for k, v in json.loads(MARKET.read_bytes()).items()}
        budgets = (10, 10000)
        tags = range(1, 14)
        with TemporaryDirectory() as tmp:
            source = Path(tmp) / "project.json"
            candidates = []
            for calls in budgets:
                source.write_text(json.dumps(dict(spec, optimization="auto-cost", expectedCalls={"client": calls})))
                opts = project.generation_options(project.read(source), 0, {})
                out = getters(tags, **opts)
                self.assertEqual(getters(tags, match_code=out.code), out)
                candidates.append(out)
            small, busy = candidates
            self.assertTrue(small.encoding.startswith("linear"))
            self.assertEqual(busy.encoding, "absolute")
            self.assertLess(len(small.code), len(busy.code))
            for horizon, winner, other in zip(budgets, candidates, reversed(candidates), strict=True):
                def estimate(image):
                    price = fixed_dispatch.hits(image.dispatch_tags, image.mode, image.encoding)
                    return len(tags) * fixed_dispatch.deployment(image.code, None) + horizon * price
                self.assertLess(estimate(winner), estimate(other))

    def test_minimax_profile(self):
        for name in ("Market", "Pool"):
            original = project.read(EXAMPLES / (name + "Auto.json"))
            plan = project.read(EXAMPLES / (name + "Minimax.json"))
            self.assertTrue(plan.guided)
            self.assertEqual(plan.history.requests, original.history.requests)
            self.assertEqual(plan.profiles["providers"], original.profiles["providers"])
            self.assertEqual(plan.profiles["client"], original.profiles["client"] | {"minimax_dispatch": True})
        for key in ("client", "providers"):
            self.assertEqual(project.profiles({key: {"minimaxDispatch": True}}), {key: {"minimax_dispatch": True}})
            with self.assertRaises(ValueError):
                project.profiles({key: {"minimaxDispatch": 1}})

    def test_read_sharing_profile(self):
        self.assertEqual(project.profiles({"client": {"shareReads": False}}), {"client": {"share_reads": False}})
        for profile in ({"providers": {"shareReads": True}}, {"client": {"shareReads": 1}},
                        {"providers": {"borrowTargets": True}}, {"client": {"borrowTargets": 1}},
                        {"providers": {"retireFormula": True}}, {"client": {"retireFormula": 1}}):
            with self.assertRaises(ValueError):
                project.profiles(profile)

    def test_receipts(self):
        plan = project.read(REPLAY)
        history = plan.history
        records = history.report()["replays"]
        self.assertEqual([(r["transactions"], r["nested"], r["gasUsed"]) for r in records],
                         [(63, 112, 3749019), (117, 313, 6306827)])
        self.assertEqual(history.requests, project.read(GUIDED).history.requests)
        self.assertIsNone(plan.requests)
        self.assertEqual(set(plan.peer_requests),
                         {q for rec in history.replays for q in rec.workload.requests[1]})
        self.assertGreater(len(plan.peer_requests), len(set(history.requests[1])))
        pool = project.read(EXAMPLES / "PoolReplay.json")
        self.assertEqual(set(pool.requests), set(pool.history.requests[0]))
        self.assertEqual(set(pool.peer_requests), set(pool.history.requests[1]))
        self.assertEqual(pool.history.report()["replays"][0]["gasUsed"], 3552682)
        # The public claim must use the read/write groups bound by the
        # client's PairCertificate. Concrete IDs are local to its witness.
        for client, tables in ((pool, True), (plan, False)):
            _, claim, proof, _ = client.history.replays[0].render(
                0, client.rules.tokens, client.indices, client.paths[0].stem, "native_decide",
                slots="Client.scalarSlots" if tables else "Client.slots", tables=tables)
            self.assertIn("Batch.ProjectReplay.firstDivergence ", claim)
            self.assertEqual("Batch.ProjectReplay.withTables " in claim, tables)
            self.assertNotIn("Client.pairReadIds", claim)
            self.assertNotIn("Client.pairWriteIds", claim)
            self.assertEqual("rd0 wr0 trace0" in claim, tables)
            self.assertEqual("Client.pairReadIds Client.pairWriteIds trace0" in proof, tables)
            rec = client.history.replays[0]
            audit, checked, applied = rec.network(
                0, client.rules.tokens, client.indices, ["clientArgs", "peerArgs"], {1: " false"},
                "Client.certified" if tables else "Client.paired", "native_decide", ["Customer", "Asset"])
            extended, same_checks, term = rec.continuations(
                0, client.rules.tokens, client.indices, ["clientArgs", "peerArgs"], {1: " false"},
                "Client.certified" if tables else "Client.paired", "native_decide", ["Customer", "Asset"])
            self.assertIn(audit, extended)
            self.assertIn("ProjectSymbolic.AutomaticAfter ", extended)
            self.assertEqual(same_checks, checked)
            self.assertIn(applied, term)
            self.assertIn("trace0Checked.1 ", term)
            self.assertIn("ProjectNetwork.Certified init0 image0 [(init1, image1)]", audit)
            self.assertEqual(audit.count("ProjectNetwork.provider "), len(client.indices))
            self.assertEqual(applied.count("ProjectNetwork.providerRule "), len(client.indices))
            self.assertEqual(applied.count("leaf1 (by rfl)"), len(client.indices))
            self.assertIn("ProjectNetwork.Replayed init0 image0 [(init1, image1)]", audit)
            self.assertEqual(audit.count("ProjectNetwork.providerResult "), len(client.indices))
            self.assertIn("ProjectNetwork.clientKeys _root_.Customer.methods", checked)
            self.assertIn("_root_.Asset.methods Provider1.pairReadIds Provider1.pairWriteIds", checked)
            for name in client.rules.tokens:
                addr = rec.workload.addresses[name]
                self.assertIn(f"Bootstrap.starts 1 {addr} trace0", checked)
                self.assertIn(f"trace0 1 {addr} peerArgs false", audit)
                self.assertIn(f"(x := {addr})", applied)
        self.assertEqual([len(r.steps) for r in history.replays], [63, 117])
        replay = project.fixed_project_replay
        for data in (b"", b"index\tx\tx\n1\t1\t2", b"index\tx\n2\t1", b"index\tx\n",
                     b"index\tx\n1\t-1", b"index\tx\n1\t1\n2\t2"):
            with self.assertRaises(ValueError):
                replay.gas_column(data, "x", 1)
        tx = next(t for t in history.trace if t["children"] and t["logs"])
        self.assertIn(", 30000, 987654321, ", replay._transaction(
            tx | dict(timestamp=987654321), history.roles, 30000))
        for change in (dict(gasLimit=0), dict(gasLimit=True), dict(output="0x0"), dict(value=1),
                       dict(timestamp=-1), dict(timestamp=True), dict(timestamp=2**256),
                       dict(ok=not tx["ok"]), dict(logs=[{}]), dict(error="out of gas"),
                       dict(children=[tx["children"][0] | dict(output="0xgg")])):
            with self.assertRaises(ValueError):
                replay._transaction(tx | change, history.roles, 30000)
        stopped = tx | dict(error="out of gas", ok=False, output="0x", logs=[], gasLimit=30000)
        child = stopped["children"][0] | dict(error="out of gas", output="0x")
        self.assertEqual(replay._transaction(stopped | dict(children=[child]), history.roles, 30000)
                         .count(".exception"), 2)
        for error in replay.EXHAUSTED:
            caught = stopped | dict(error="execution reverted", children=[child | dict(error=error)])
            self.assertEqual(replay._transaction(caught, history.roles, 29500).count(".exception"), 1)
        for change in (dict(type="CREATE"), dict(ok=True), dict(gasLimit=30001), dict(output="0x00"),
                       dict(logs=tx["logs"]), dict(error="bad opcode"),
                       dict(role=next(k for k, v in history.roles.items() if v)),
                       dict(children=[child | dict(output="0x01")]),
                       dict(error="execution reverted", children=[child | dict(error="bad opcode")])):
            with self.assertRaises(ValueError):
                replay._transaction(stopped | change, history.roles, 30000)

    def test_receipt_access_lists(self):
        from verify_three_pool import receipts
        old = receipts(ROOT / "bench/results/three_pool")
        rows = old.workload.trace
        create = rows[0]
        call = next(t for t in rows if t["children"])
        self.assertEqual((create["type"], call["type"]), ("CREATE", "CALL"))
        entry = dict(address=f"0x{27:040x}", storageKeys=[f"0x{k:064x}" for k in (8, 0, 8)])
        access = [entry, dict(address=entry["address"], storageKeys=[])]
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            shutil.copyfile(ROOT / "bench/results/three_pool/gas.tsv", folder / "gas.tsv")

            def parse():
                (folder / "history.jsonl").write_text("\n".join(map(json.dumps, rows)))
                return receipts(folder)

            # Test the receipt encoder, not the EVM gas check on a changed transaction.
            for tx in (create, call):
                tx["accessList"] = []
            self.assertEqual(parse().steps, old.steps)
            for tx in (create, call):
                tx["accessList"] = access
            changed = parse()
            self.assertEqual(changed.workload.requests, old.workload.requests)
            self.assertNotEqual(changed.workload.digest, old.workload.digest)
            for tx in (create, call):
                i = tx["index"] - 1
                # The last two transaction fields are access and initialFunds.
                suffix = ", [], []⟩"
                self.assertTrue(old.steps[i].endswith(suffix))
                self.assertEqual(changed.steps[i], old.steps[i].removesuffix(suffix) +
                                 ", [(27, [8, 0, 8]), (27, [])], []⟩")
                for bad in (None, {}, [dict(entry, storageKeys=[True])], [dict(entry, address="0xaa")],
                            [dict(entry, storageKeys=["0x00"])], [dict(entry, extra=0)]):
                    tx["accessList"] = bad
                    with self.assertRaisesRegex(ValueError, "access"):
                        parse()
                tx["accessList"] = access
            for bad in ([], access, None):
                call["children"][0]["accessList"] = bad
                with self.assertRaisesRegex(ValueError, "child"):
                    parse()
                with self.assertRaisesRegex(ValueError, "child"):
                    project.fixed_project_replay._transaction(call, old.workload.roles, 30000)

    def test_history(self):
        plan = project.read(GUIDED)
        observed = plan.history
        self.assertTrue(plan.guided)
        self.assertEqual(list(map(len, observed.requests)), [41, 130])
        self.assertEqual((observed.rows, observed.nested), (63, 112))
        self.assertEqual(observed.counts, dict(coinX=60, coinY=51, shares=19, market=41))
        self.assertEqual(list(map(len, observed.targets)), [41, 130])
        self.assertEqual(set(observed.targets[1]),
                         {observed.addresses[key] for key in ("coinX", "coinY", "shares")})
        latest = project.read(EXAMPLES / "MarketAuto.json")
        latest.profiles["providers"].update(invert_max=True)
        history = list(project.generation_options(latest, 1, {})["allowance_history"])
        self.assertEqual([target for target, *_ in history], observed.targets[1])
        self.assertEqual([tuple(args) for _, *args in history], observed.requests[1])
        forecasts = {}
        result = project.generation_options(plan, 1, forecasts)["workload"]({})
        self.assertEqual(result, forecasts[1])
        self.assertEqual(sum(result["call_weights"].values()), 130)
        self.assertEqual(result["expected_calls"], 43)
        rows = [(0, 0, bytes.fromhex(data)) for data in
                ("ab", "", "a9059cbb", "a9059cbb" + "00"*64, "23b872dd" + "00"*95 + "01")]
        methods = dict(transfer=(0xa9059cbb, 2, False), transferFrom=(0x23b872dd, 3, False))
        self.assertEqual(project.fixed_project_history.forecast(rows, 2, methods), dict(
            expected_calls=3, zero_transfer_percent=50,
            call_weights={"0xab000000": 1, "0x00000000": 1, "transfer": 2, "transferFrom": 1}))

    def test_history_bad_inputs(self):
        spec = json.loads(GUIDED.read_bytes())
        for name in ("client", "rules", "providers", "peerScope"):
            spec[name] = str(EXAMPLES / spec[name])
        source = EXAMPLES / spec["history"]["file"]
        rows = list(map(json.loads, source.read_bytes().splitlines()))
        child = next(row["children"][0] for row in rows if row["children"])
        with TemporaryDirectory() as tmp:
            path, log = Path(tmp) / "project.json", Path(tmp) / "calls.jsonl"
            spec["history"]["file"] = str(log)
            path.write_text(json.dumps(spec))
            for item, key, bad in ((rows[0], "ok", False), (rows[1], "to", rows[0]["to"]),
                                   (rows[2], "index", 4), (child, "from", rows[0]["from"]),
                                   (child, "type", "DELEGATECALL"), (child, "children", [{}]),
                                   (child, "value", True), (child, "input", "0xf")):
                old = item.get(key)
                item[key] = bad
                log.write_text("\n".join(map(json.dumps, rows)))
                with self.assertRaises(ValueError):
                    project.read(path)
                if old is None:
                    del item[key]
                else:
                    item[key] = old
            log.write_bytes(source.read_bytes())
            self.assertTrue(project.read(path).guided)
            spec["optimization"]["client"]["expectedCalls"] = 1
            path.write_text(json.dumps(spec))
            with self.assertRaisesRegex(ValueError, "conflicts"):
                project.read(path)

    def test_roles(self):
        plan = project.read(MARKET)
        self.assertEqual(plan.roles, dict.fromkeys(["coinX", "coinY", "shares"], "provider1"))
        self.assertEqual(plan.paths, [EXAMPLES / "LiquidityMarket.lean", EXAMPLES / "Token.lean"])
        self.assertIsNone(plan.requests)
        self.assertEqual(len(plan.peer_requests), 8)
        self.assertTrue(project.read(POOL).requests)

    def test_named(self):
        spec = {"client": "LiquidityMarket.lean", "rules": str(EXAMPLES / "LiquidityMarket.peers.rules"),
                "providers": {"shares": "Token.lean", "coinY": "Credits.lean", "coinX": "Token.lean"}}
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "local.json"
            path.write_text(json.dumps(spec))
            self.assertEqual(project.read(path).indices, [1, 2, 1])
            for invalid in ({"trust": "native"}, {"providers": {"coinX": "Token.lean"}},
                            {"client": 1}, {"peerScope": None}):
                path.write_text(json.dumps(spec | invalid))
                with self.assertRaises(ValueError):
                    project.read(path)
            path.write_text('{"client": 1, "client": 2}')
            with self.assertRaisesRegex(ValueError, "Duplicate JSON key"):
                project.read(path)

    def test_existing_output(self):
        with TemporaryDirectory() as tmp:
            with self.assertRaises(FileExistsError):
                project.run("build", MARKET, Path(tmp), "native")
            with self.assertRaises(ValueError):
                project.run("verify", MARKET, Path(tmp) / "missing", "native")

    def test_optimization(self):
        self.assertTrue(project.read(EXAMPLES / "MarketShared.json").profiles["client"]["share_payments"])
        plan = project.read(EXAMPLES / "MarketProfiled.json")
        self.assertFalse(plan.profiles["providers"]["guarded"])
        self.assertEqual(sum(plan.profiles["providers"]["call_weights"].values()), 47)
        pairs = project.profiles({"providers": {"compactPairs": True}})
        self.assertTrue(pairs["providers"]["compact_pairs"])
        for bad in ({"client": {"directEntry": True}}, {"client": {"expectedCalls": False}},
                    {"providers": {"placeGetters": 1}}, {"client": {"placeGetters": True}},
                    {"providers": {"compactPairs": 1}}, {"client": {"compactPairs": True}},
                    {"providers": {"callWeights": {"ignored": -1}}},
                    {"providers": {"zeroTransferPercent": 5}},
                    {"providers": {"directEntry": 1}}, {"client": {"sharePayments": 1}},
                    {"providers": {"sharePayments": True}}, {"trust": "z3"}):
            with self.assertRaises(ValueError):
                project.profiles(bad)

    def test_call_history(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "requests.json"
            rows = [{"from": "0x" + "01" * 20, "data": d, "value": "0x1"}
                    for d in ("0xab", "0xab000000", "0x", "0xAB00000001")]
            path.write_text(json.dumps(rows))
            hints = {"callHistory": path.name, "placeMethods": True}
            spec = {"client": hints, "providers": {**hints, "zeroTransferPercent": 10}}
            profiles = project.profiles(spec, base=path.parent)
            for role in spec:
                self.assertEqual(profiles[role]["call_history"], {"0xab000000": 3, "0x00000000": 1})
                self.assertTrue(profiles[role]["place_methods"])
            for bad in ({"callWeights": {"x": 1}}, {"placeMethods": 1}, {"callHistory": False}):
                with self.assertRaises(ValueError):
                    project.profiles({"client": {**hints, **bad}}, base=path.parent)
            for invalid in ([], [{"data": "0x"}], [{"from": rows[0]["from"], "data": "0x1"}]):
                path.write_text(json.dumps(invalid))
                with self.assertRaises(ValueError):
                    project.profiles(spec, base=path.parent)

    def test_checks(self):
        plan = project.read(CHECKS)
        self.assertEqual(set(plan.checks), {"owners", "four-keys"})
        self.assertEqual(len(plan.checks["four-keys"]["peer_requests"]), 6)
        self.assertEqual(plan.checks["owners"]["rules"], plan.rules)
        self.assertEqual(project.obligations(**plan.checks["owners"])["peerAllowances"],
                         json.loads((EXAMPLES / "Market.allowances.json").read_bytes())["allowances"])
        spec = {k: str(EXAMPLES / v) for k, v in json.loads(MARKET.read_bytes()).items()}
        override = {"peerScope": str(EXAMPLES / "Market.allowances.json")}
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "test.json"
            for bad in ({}, [], {"../x": override}, {"empty": {}}, {"other": {"optimization": {}}},
                        {"duplicate": {"rules": spec["rules"]}}, {"a": override, "b": override}):
                path.write_text(json.dumps(spec | {"checks": bad}))
                with self.assertRaises(ValueError):
                    project.read(path)


def reject_short_scope(tmp):
    spec = json.loads(GUIDED.read_bytes())
    for field in ("client", "providers", "rules"):
        spec[field] = str(EXAMPLES / spec[field])
    spec["history"]["file"] = str(EXAMPLES / spec["history"]["file"])
    spec["peerScope"] = str(EXAMPLES / "LiquidityToken.scope.json")
    source, out = tmp / "missing.json", tmp / "bad"
    source.write_text(json.dumps(spec))
    result = subprocess.run([sys.executable, "-B", "scripts/hence_alpha.py", "build", source, out,
                             "--engine", "project", "--trust", "native"], cwd=ROOT,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if not result.returncode or out.exists() or "history exceeds allowance scope" not in result.stdout:
        raise AssertionError(result.stdout[-2000:])
    print("Lean rejected the incomplete allowance scope and published no project.")


def reject_receipts(tmp):
    spec = json.loads(REPLAY.read_bytes())
    for field in ("client", "providers", "rules"):
        spec[field] = str(EXAMPLES / spec[field])
    h = spec["history"]
    log = EXAMPLES / h["file"]
    rows = list(map(json.loads, log.read_bytes().splitlines()))
    fee = EXAMPLES / h["replay"][0]["gas"]
    table = fee.read_text().splitlines()
    col = table[0].split("\t").index("MarketGuided")
    header, *rest = table
    first = rest[0].split("\t")
    first[col] = str(int(first[col]) + 1)
    (tmp / "off.tsv").write_text("\n".join([header, "\t".join(first), *rest[1:]]))
    h["file"] = str(log)
    h["replay"] = [dict(gas="off.tsv", column="MarketGuided")]
    tx = next(t for t in rows if t["logs"])
    tx["logs"][0]["topics"][0] = "0x" + "00"*32
    (tmp / "event.jsonl").write_text("\n".join(map(json.dumps, rows)))
    rows = list(map(json.loads, log.read_bytes().splitlines()))
    tx = next(t for t in rows if t["children"])
    tx["children"][0]["output"] = "0xff"
    (tmp / "child.jsonl").write_text("\n".join(map(json.dumps, rows)))
    for f in ("event.jsonl", "child.jsonl"):
        h["replay"].append(dict(file=f, gas=str(fee), column="MarketGuided"))
    source, out = tmp / "altered.json", tmp / "bad"
    source.write_text(json.dumps(spec))
    result = subprocess.run([sys.executable, "-B", "scripts/hence_alpha.py", "build", source, out,
                             "--engine", "project", "--trust", "native"], cwd=ROOT,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if not result.returncode or out.exists() or not all(
            f"trace{i}" in result.stdout for i in range(3)):
        raise AssertionError(result.stdout[-2500:])
    print("Lean rejected altered gas, topic and child output. No package was published.")


def replay(package, tmp, anvil, source):
    def run(name, *params):
        subprocess.run([sys.executable, "-B", "scripts/" + name + ".py", *params], cwd=ROOT, check=True)

    if package is None:
        package = tmp / "original"
        run("hence", "build", source, package, "--engine", "project", "--trust", "native")
    run("hence", "verify", source, package, "--engine", "project", "--trust", "native")
    manifest = json.loads((package / "project.json").read_bytes())
    assert manifest["roles"] == project.read(MARKET).roles
    assert set(manifest["images"]) == {"client", "provider1"}
    cert = (package / "Linked.lean").read_bytes()
    audit = json.loads((package / "Linked.lean.trust.json").read_bytes())
    assert audit["theorem"] == "Hence.Request.delivered"
    assert audit["sourceProofSHA256"] == sha256(cert).hexdigest()
    assert {a["provider"] for a in audit["additional"]} == {"native_decide"}
    delivery = cert.split(b"def Delivery : Prop :=", 1)[1].split(b"#eval", 1)[0]
    assert b"Batch.Asset.MixedCheckedStock " in delivery
    assert delivery.count(b"Batch.Asset.MixedTripleHistory ") == 3
    assert delivery.count(b"Batch.Asset.MixedHistory ") == 2
    if manifest["peerScopeRequests"]:
        assert b"GeneralSettlement p0 rd0 wr0 Provider1.condition r1 gs1 rd1 wr1" in delivery
        general = cert.split(b"def GeneralSettlement ", 1)[1].split(b"def Delivery", 1)[0]
        assert general.count(b"Batch.Asset.MixedTripleHistory ") == 3
        assert general.count(b"Batch.Asset.MixedHistory ") == 2
        assert b"Batch.Asset.MixedCheckedStock (mixedProvider1General " in general
    if source in (GUIDED, REPLAY):
        history = manifest["history"]
        assert history["nested"] == 112 and history["transactions"] == 63
        assert b"Batch.PairScope.Contains " in cert and b"theorem observedScope1" in cert
        assert history["forecasts"]["provider1"]["expected_calls"] == 43
        assert sum(history["forecasts"]["provider1"]["call_weights"].values()) == 130
        if source == REPLAY:
            assert cert.count(b"ProjectNetwork.Certified ") == 2
            assert cert.count(b"ProjectNetwork.providerRule ") == 3 * len(manifest["roles"])
            for i in range(2):
                assert f"theorem trace{i}Checked ".encode() in cert
                assert f"ProjectNetwork.complete trace{i}Ready ".encode() in cert
                assert f"trace{i}Checked.1 ".encode() in cert
                assert cert.count(f"startedDomain trace{i} ".encode()) == len(manifest["roles"])
                assert f"theorem trace{i}Executed ".encode() in cert
                assert f"ProjectReplay.requests trace{i} 1".encode() in cert
            assert cert.count(b"ProjectNetwork.Replayed ") == 2
            assert cert.count(b"Batch.ProjectReplay.firstDivergence ") == 4
            assert cert.count(b"Batch.ProjectReplay.binds ") == 4
            assert [r["gasUsed"] for r in history["replays"]] == [3749019, 6306827]
    if source == CHECKS:
        assert manifest["checks"]["four-keys"]["peerScopeRequests"] == 6
        assert len(manifest["checks"]["owners"]["peerAllowances"]) == 5
        for name in ("owners", "four-keys"):
            path = package / "checks" / (name + ".lean")
            report = json.loads(path.with_suffix(".lean.trust.json").read_bytes())
            assert report["sourceProofSHA256"] == sha256(path.read_bytes()).hexdigest()
            assert report["theorem"] == audit["theorem"]
            assert (b"theorem scopeKeys1" in path.read_bytes()) == (name == "owners")
    candidate = tmp / "copy"
    shutil.copytree(package, candidate)
    for file in sorted(package.rglob("*")):
        if file.is_file():
            changed = candidate / file.relative_to(package)
            changed.write_bytes(file.read_bytes() + b" ")
            with unittest.TestCase().assertRaisesRegex(ValueError, "differs from independent rebuild"):
                project.compare(package, candidate)
            shutil.copyfile(file, changed)
    if anvil:
        run("test_liquidity_interleave", package / "client", package / "provider1", "--check-scope", EXAMPLES)
    print("Joint bytecode, scope and trust replay passed. Changes to every project file were rejected.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--checks", action="store_true")
    mode.add_argument("--guided", action="store_true")
    mode.add_argument("--receipts", action="store_true")
    mode.add_argument("--bad-receipts", action="store_true")
    mode.add_argument("--short-scope", action="store_true")
    parser.add_argument("--package", type=Path)
    parser.add_argument("--anvil", action="store_true")
    args = parser.parse_args()
    if not unittest.main(argv=[sys.argv[0]], exit=False).result.wasSuccessful():
        sys.exit(1)
    if args.short_scope:
        with TemporaryDirectory() as tmp:
            reject_short_scope(Path(tmp))
    if args.bad_receipts:
        with TemporaryDirectory() as tmp:
            reject_receipts(Path(tmp))
    if args.linked or args.checks or args.guided or args.receipts or args.anvil or args.package:
        with TemporaryDirectory() as tmp:
            source = REPLAY if args.receipts else GUIDED if args.guided else CHECKS if args.checks else MARKET
            replay(args.package.absolute() if args.package else None, Path(tmp), args.anvil, source)

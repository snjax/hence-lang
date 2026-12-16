"""Pure JSON-to-Lean checks for Market activation requests."""
import json
import unittest

from market_history import materialized, render


REQUEST = dict(sender=100, gas=150000, data="0x")
BATCH = dict(sender=100, nonce=7, gas=10000000, fuel=2048, requests=[REQUEST])


def output(**fields):
    return render(json.dumps({**BATCH, **fields}).encode())


class MarketHistory(unittest.TestCase):
    def test_defaults(self):
        lean = output()
        self.assertEqual(lean, output(accounts=[], access=[], requests=[
            dict(REQUEST, readOnly=False, value=0, keep=True)]))
        self.assertIn("def replayBatch : Market.Replay.Batch :=", lean)
        self.assertIn("let sender : World.Address := 100", lean)
        self.assertIn("let nonce : Nat := 7", lean)
        self.assertIn("let owner := EVM.Create.address sender nonce", lean)
        self.assertIn("owner := owner, codeAt := owner, sender := 100", lean)
        self.assertIn("value := 0, data := [], gas := 150000, readOnly := false", lean)
        self.assertIn("opening := none, keep := true", lean)
        self.assertIn("gas := 10000000, access := []", lean)
        self.assertIn("def replayFuel : Nat := 2048", lean)
        self.assertIn("inputs := []", output(requests=[]))
        self.assertEqual(output(accounts=[dict(address=0)]), output(accounts=[
            dict(address=0, nonce=0, balance=0, storage=[], code="0x")]))

    def test_ledger_and_order(self):
        account = dict(address=400, balance=500, nonce=17, code="0x00aF", storage=[[0, 20]])
        sibling = dict(REQUEST, sender=401, value=17, data="0x0001ff")
        start = dict(REQUEST, timestamp=0, readOnly=True, keep=False)
        lean = output(accounts=[account, dict(address=401, storage=[[0, 30]])],
                      access=[[400, [1, 0]], [401, []]], requests=[start, sibling, sibling])
        self.assertIn("[(400, 500), (401, 0)]", lean)
        self.assertIn("[(400, 17), (401, 0)]", lean)
        self.assertIn("[(400, [0, 175]), (401, [])]", lean)
        self.assertIn("[((400, 0), 20), ((401, 0), 30)]", lean)
        self.assertIn("original := readSlot, current := readSlot", lean)
        self.assertIn("access := [(400, [1, 0]), (401, [])]", lean)
        first = "readOnly := true }, opening := some {timestamp := 0}, keep := false"
        second = "sender := 401, value := 17, data := [0, 1, 255]"
        self.assertLess(lean.index(first), lean.index(second))
        self.assertEqual(lean.count(second), 2)
        self.assertEqual(lean.count("opening := none"), 2)

    def test_schema(self):
        for key in BATCH:
            with self.subTest(key=key), self.assertRaises(ValueError):
                render(json.dumps({k: v for k, v in BATCH.items() if k != key}).encode())
        for raw in (b"[]", b"\xff", b"{", b"null",
                    json.dumps(BATCH).encode().replace(b'"data":', b'"keep":true,"keep":true,"data":')):
            with self.subTest(raw=raw), self.assertRaises(ValueError):
                render(raw)
        for fields in (dict(owner=5), dict(accounts={}), dict(accounts=[{}]),
                       dict(accounts=[dict(address=1, transient=[])]),
                       dict(requests=None), dict(requests=[dict(REQUEST, outcome=0)]),
                       dict(requests=[dict(REQUEST, keep=1)]), dict(requests=[dict(REQUEST, readOnly=0)]),
                       dict(requests=[dict(REQUEST, timestamp=None)]), dict(requests=[dict(sender=2, gas=5)]),
                       dict(access=[[1]]), dict(access=[[1, ""]]), dict(access=[[1, [], 2]]),
                       dict(accounts=[dict(address=1, storage=[None])])):
            with self.subTest(fields=fields), self.assertRaises(ValueError):
                output(**fields)

    def test_request_access(self):
        new = dict(REQUEST, timestamp=42)
        self.assertEqual(output(requests=[new]), output(requests=[dict(new, access=[])]))
        rendered = output(requests=[dict(new, access=[[200, [99, 101]], [201, []]]), REQUEST])
        self.assertIn("acl : EVM.Deployment.AccessList := [(200, [99, 101]), (201, [])]", rendered)
        self.assertEqual(rendered.count("opening := none"), 1)
        for invalid in (dict(REQUEST, access=[]), dict(new, access=[[100, [1, 1]]]),
                        dict(new, access=[[100, []], [100, []]]), dict(new, access=[[2**160, []]]),
                        dict(new, access=[[200, [2**256]]])):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                output(requests=[invalid])

    def test_duplicates(self):
        for fields in (dict(accounts=[dict(address=1)] * 2),
                       dict(accounts=[dict(address=2, storage=[[0, 20], [0, 21]])]),
                       dict(access=[[1, []], [1, [0]]]), dict(access=[[1, [2, 2]]])):
            with self.subTest(fields=fields), self.assertRaises(ValueError):
                output(**fields)

    def test_widths(self):
        address, word, u64 = 2**160, 2**256, 2**64
        for width, patch in (
            (address, lambda n: dict(sender=n)),
            (u64 - 1, lambda n: dict(nonce=n)),
            (u64, lambda n: dict(gas=n)),
            (u64, lambda n: dict(fuel=n)),
            (address, lambda n: dict(accounts=[dict(address=n)])),
            (word, lambda n: dict(accounts=[dict(address=0, balance=n)])),
            (u64, lambda n: dict(accounts=[dict(address=0, nonce=n)])),
            (word, lambda n: dict(accounts=[dict(address=1, storage=[[n, 0]])])),
            (word, lambda n: dict(accounts=[dict(address=1, storage=[[0, n]])])),
            (address, lambda n: dict(access=[[n, []]])),
            (word, lambda n: dict(access=[[0, [n]]])),
            (address, lambda n: dict(requests=[dict(REQUEST, sender=n)])),
            (u64, lambda n: dict(requests=[dict(REQUEST, gas=n)])),
            (word, lambda n: dict(requests=[dict(REQUEST, value=n)])),
            (word, lambda n: dict(requests=[dict(REQUEST, timestamp=n)])),
        ):
            self.assertIn(str(width - 1), output(**patch(width - 1)))
            for bad in (width, -1, False, 1.0, "1"):
                with self.subTest(fields=patch(bad)), self.assertRaises(ValueError):
                    output(**patch(bad))

    def test_certified_tokens(self):
        accounts = [dict(address=400, code="0x00"), dict(address=600, code="0x1234")]
        first = dict(address=600, creator=500)
        second = dict(address=400, creator=101,
                      transfers=[dict(to=200, amount=60), dict(to=200, amount=1)],
                      approvals=[dict(owner=200, spender=700, amount=42),
                                 dict(owner=200, spender=700, amount=0)])
        base = output(accounts=accounts)
        self.assertTrue(base.endswith("def replayFuel : Nat := 2048\n"))
        self.assertNotIn("replayTokens", base)
        lean = output(accounts=accounts, certifiedTokens=[first, second])
        self.assertEqual(lean, base + """
def replayTokens : List IR.Auto.TokenSeed.Seed := [{ address := 600, creator := 500, transfers := [], approvals := [] },
  { address := 400, creator := 101, transfers := [(200, 60), (200, 1)], approvals := [(200, 700, 42), (200, 700, 0)] }]
""")
        self.assertEqual(lean, output(accounts=accounts, certifiedTokens=[
            dict(first, transfers=[], approvals=[]), second]))

    def test_materialized_tokens(self):
        seed = dict(address=401, creator=500, materialize=True,
                    transfers=[dict(to=700, amount=9), dict(to=700, amount=4)],
                    approvals=[dict(owner=700, spender=800, amount=3),
                               dict(owner=700, spender=800, amount=0)])
        compact = output(certifiedTokens=[seed])
        self.assertLess(compact.index("def replayTokens"), compact.index("def replayBatch"))
        self.assertIn("nonces : List (Nat × Nat) := [(401, 1)]", compact)
        self.assertIn("transfers := [(700, 9), (700, 4)]", compact)
        self.assertIn("approvals := [(700, 800, 3), (700, 800, 0)]", compact)
        self.assertIn("models.map fun t => (t.address.val, Token.code)", compact)
        self.assertIn("match t.initial with", compact)
        self.assertIn("Token.cells t.creator.val [] t.extra", compact)
        self.assertIn("((t.address.val, c.slot), s c.key)", compact)

        # Mixed histories must preserve explicit bytes and physical slots.
        actual = dict(address=400, code="0x00af", storage=[[10, 23]])
        control = dict(address=400, creator=500)
        mixed = dict(accounts=[actual, dict(address=401, balance=44, nonce=17)],
                     certifiedTokens=[seed, control, dict(address=300, creator=500, materialize=True)])
        text = output(**mixed)
        self.assertEqual(materialized(mixed), [401, 300])
        self.assertIn("([401, 300] : List Nat).contains t.address.val", text)
        self.assertIn("[(400, 0), (401, 44)]", text)
        self.assertIn("[(400, 0), (401, 17), (300, 1)]", text)
        self.assertIn("[(400, [0, 175])]", text)
        self.assertIn("[((400, 10), 23)]", text)
        self.assertEqual(materialized(BATCH), [])
        self.assertEqual(materialized(dict(certifiedTokens=[control])), [])
        self.assertEqual(output(accounts=[actual], certifiedTokens=[control]),
                         output(accounts=[actual], certifiedTokens=[dict(control, materialize=False)]))

    def test_materialization_requires_opt_in_and_fresh_slots(self):
        seed = dict(address=400, creator=500, materialize=True)
        for flag in (0, 1, None, "true", [], {}):
            with self.subTest(flag=flag), self.assertRaises(ValueError):
                output(accounts=[dict(address=400, code="0x00")], certifiedTokens=[dict(seed, materialize=flag)])
        for state in (dict(code="0x"), dict(code="0x00"), dict(storage=[]), dict(storage=[[0, 1]])):
            with self.subTest(state=state), self.assertRaisesRegex(ValueError, "code or storage"):
                output(accounts=[dict(address=400, **state)], certifiedTokens=[seed])
        other = dict(address=401, creator=500)
        for tokens in ([dict(seed, materialize=False)], [seed, other],
                       [seed, dict(seed, materialize=False)]):
            with self.subTest(tokens=tokens), self.assertRaises(ValueError):
                output(certifiedTokens=tokens)
        with self.assertRaises(ValueError):
            output(accounts=[dict(address=400, nonce=2**64)], certifiedTokens=[seed])

    def test_certified_token_schema(self):
        token = dict(address=400, creator=500)
        installed = [dict(address=400, code="0x00")]
        for accounts in ([], [dict(address=400)], [dict(address=400, code="0x")],
                         [dict(address=401, code="0x00")]):
            with self.subTest(accounts=accounts), self.assertRaises(ValueError):
                output(accounts=accounts, certifiedTokens=[token])
        for seeds in (None, {}, [], [None], [dict(address=400)], [dict(creator=500)],
                      [token, dict(token, creator=501)], [dict(token, extra=0)],
                      [dict(token, transfers=None)], [dict(token, approvals={})],
                      [dict(token, transfers=[dict(to=1)])],
                      [dict(token, transfers=[dict(to=1, amount=2, sender=3)])],
                      [dict(token, approvals=[dict(owner=1, amount=2)])],
                      [dict(token, approvals=[dict(owner=1, spender=2, amount=3, extra=0)])]):
            with self.subTest(seeds=seeds), self.assertRaises(ValueError):
                output(accounts=installed, certifiedTokens=seeds)

    def test_certified_token_widths(self):
        addr, word = 2**160, 2**256
        token = dict(address=addr - 1, creator=0)
        accounts = [dict(address=addr - 1, code="0xff")]
        for width, patch in (
            (addr, lambda n: dict(address=n)),
            (addr, lambda n: dict(creator=n)),
            (addr, lambda n: dict(transfers=[dict(to=n, amount=0)])),
            (word, lambda n: dict(transfers=[dict(to=0, amount=n)])),
            (addr, lambda n: dict(approvals=[dict(owner=n, spender=0, amount=1)])),
            (addr, lambda n: dict(approvals=[dict(owner=0, spender=n, amount=1)])),
            (word, lambda n: dict(approvals=[dict(owner=0, spender=0, amount=n)])),
        ):
            output(accounts=accounts, certifiedTokens=[dict(token, **patch(width - 1))])
            for bad in (width, -1, False, 1.0, "1"):
                with self.subTest(fields=patch(bad)), self.assertRaises(ValueError):
                    output(accounts=accounts, certifiedTokens=[dict(token, **patch(bad))])

    def test_byte_literals(self):
        for bad in ("", "00", "0x0", "0xg0", "0x00 11", "0x00\n", "0x00] }\n#eval 1", 0, []):
            with self.subTest(data=bad), self.assertRaises(ValueError):
                output(requests=[dict(REQUEST, data=bad)])
            with self.subTest(code=bad), self.assertRaises(ValueError):
                output(accounts=[dict(address=100, code=bad)])


if __name__ == "__main__":
    unittest.main()

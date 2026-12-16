"""Negative controls for the six-method ledger and the matched Cancun benchmark."""
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

import token_compilers as bench
from scenario import Case, MAX, ZERO

OWNER, SPENDER, DST = ["0x" + f"{i:040x}" for i in (1, 2, 3)]


class TokenLedger(unittest.TestCase):
    def setUp(self):
        self.model = bench.Ledger({"supply": MAX}, [OWNER, SPENDER, DST], "token",
                                  {"Transfer": "Transfer", "Approval": "Approval"})

    def move(self, caller, method, *args, ok=True):
        before = self.model.balances.copy(), self.model.allowances.copy()
        actual, data, logs = self.model.step(Case("", caller, method, args))
        self.assertEqual((actual, data), (ok, "0x"+bench.word(1) if ok else "0x"))
        self.assertEqual(len(logs), int(ok))
        if not ok:
            self.assertEqual((self.model.balances, self.model.allowances), before)
        self.assertEqual(sum(self.model.balances.values()), MAX)
        return logs

    def test_zero_address(self):
        logs = self.move(OWNER, "transfer", ZERO, MAX)
        self.assertEqual(logs, [self.model.event("Transfer", OWNER, ZERO, MAX)])
        self.move(ZERO, "approve", ZERO, 4)
        self.move(ZERO, "transferFrom", ZERO, DST, 4)
        self.assertEqual(self.model.allowances[ZERO, ZERO], 0)
        self.assertEqual(self.model.balances[ZERO], MAX-4)

    def test_atomic_failure_and_alias(self):
        self.move(OWNER, "approve", SPENDER, 4)
        self.move(SPENDER, "transferFrom", OWNER, OWNER, 5, ok=False)
        self.move(SPENDER, "transferFrom", OWNER, OWNER, 3)
        self.assertEqual(self.model.allowances[OWNER, SPENDER], 1)
        self.assertEqual(self.model.balances[OWNER], MAX)
        self.move(OWNER, "transfer", DST, MAX)
        self.move(SPENDER, "transferFrom", OWNER, OWNER, 1, ok=False)
        self.move(DST, "approve", SPENDER, MAX)
        self.move(SPENDER, "transferFrom", DST, OWNER, MAX)
        self.assertEqual(self.model.allowances[DST, SPENDER], MAX)


class ReplayControls(unittest.TestCase):
    def test_static_and_zero_address_mismatch(self):
        """A different static outcome or a zero-address ban must invalidate a comparison."""
        bench.toolchain.activate()
        for strict in (False, True):
            with self.subTest(strict=strict), TemporaryDirectory() as folder:
                src = bench.references(strict)["sol"]["mapping"]
                if strict:
                    pattern = "uint256 funds = balances[owner];"
                    src = src.replace(pattern, "require(dst != address(0)); " + pattern)
                path = Path(folder)
                (path/"Token.sol").write_text(src)
                abi = []
                _, (init, rt, _) = next(bench.toolchain.builds("Token", path, check_abi=abi.extend))
                bench.check_abi(abi)
                with bench.chain.anvil() as rpc:
                    with self.assertRaisesRegex(AssertionError, "zeroReceiver" if strict else "selfInsufficient"):
                        bench.replay(rpc, bytes.fromhex(init), bytes.fromhex(rt), abi, strict=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    unittest.main()

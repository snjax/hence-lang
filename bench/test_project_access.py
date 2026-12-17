"""Compare both project exporters on the same Cancun CREATE/CALL transactions."""
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
import unittest

from anvil_history import record, serialize
import project_market as market


class AccessLists(unittest.TestCase):
    def test_round_trip(self):
        with TemporaryDirectory() as tmp, market.chain.anvil() as rpc:
            folder = Path(tmp)
            for part in ("creation", "runtime"):
                shutil.copyfile(market.liq.ROOT / f"backend/token.{part}.hex", folder / f"{part}.hex")
            roles = ("coin", "client")
            images = dict.fromkeys(roles, market.code(folder))
            history = market.History(rpc, [folder, folder], [[], []], roles=roles)
            selector = "0x18160ddd"
            history.methods[selector] = "totalSupply"
            sender, spare = rpc.call("eth_accounts")[:2]
            # Both addresses and keys are billed with multiplicity, even if unused.
            access = [dict(address=spare, storageKeys=["0x" + "00"*32]*2),
                      dict(address=spare, storageKeys=[])]
            base = {"from": sender, "gas": hex(500000), "data": "0x" + history.token[0].hex()}
            coin = history.send(dict(base, accessList=access))["contractAddress"]
            client = history.send(dict(base, accessList=[]))["contractAddress"]
            history.send(dict(base, to=coin, data=selector, accessList=access))
            history.send(dict(base, to=client, data=selector))
            args = rpc.call, roles, images, history.methods
            rows, used = record(*args, access_lists={1: access, 3: access})
            self.assertEqual((rows, used), record(*args))
            self.assertEqual(used, history.gas)
            for i in (0, 2):
                self.assertEqual(used[i] - used[i+1], 2*2400 + 2*1900)
                self.assertNotIn("accessList", rows[i+1])
            for row, sent in zip(rows, history.steps, strict=True):
                self.assertEqual(row, dict(sent, timestamp=row["timestamp"]))
            for mismatch in ({1: access}, {1: access, 3: access, 5: []}):
                with self.assertRaisesRegex(ValueError, "access list"):
                    record(*args, access_lists=mismatch)

            for name, data in serialize(rows, used, "Gas").items():
                (folder / name).write_text(data)
            workload = market.fixed_project.fixed_project_history.read(
                folder / "history.jsonl", "client", ["coin"], [1])
            replay = market.fixed_project.fixed_project_replay.Replay(workload, folder / "gas.tsv", "Gas")
            expected = [(int(spare, 16), [0, 0]), (int(spare, 16), [])]
            for i, step in enumerate(replay.steps):
                self.assertTrue(step.endswith(f", {expected if i % 2 == 0 else []}⟩"))


if __name__ == "__main__":
    unittest.main()

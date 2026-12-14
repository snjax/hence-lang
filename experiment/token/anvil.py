"""Check the exact initcode and replay both ERC-20 suites on local Anvil."""
import json
import sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions required")
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "erc20"))
import build
import chain


def main():
    cfg = build.configuration()
    ref = build.compile_token("Reference", cfg, 1_000_000, True)
    for kind in ("creation", "runtime"):
        assert ref[kind] == (ROOT / f"erc20/reference.{kind}.hex").read_text().strip()
    candidate = dict(ref, creation=(HERE / "creation.hex").read_text().strip(),
                     runtime=(ROOT / "dispatch/erc20.runtime.hex").read_text().strip())
    original = (ROOT / "dispatch/erc20.creation.hex").read_text().strip()
    rows = json.loads((ROOT / "dispatch/erc20.gas.json").read_text())["calls"]
    with chain.anvil() as rpc:
        for validation in (False, True):
            baseline, checked = [chain.measure(rpc, t, dict(cfg, typedBalance=True),
                                                validation_only=validation) for t in (ref, candidate)]
            for field in ("steps", "states"):
                assert baseline[field] == checked[field], field
            assert baseline["deployment"]["logs"] == checked["deployment"]["logs"]
            print("validation" if validation else "main", len(checked["steps"]), "steps matched")
            if not validation:
                print("deployment gas", baseline["deployment"]["gas"], checked["deployment"]["gas"])
                for result, variant in ((baseline, "original"), (checked, "checked")):
                    assert result["gas"] == {k: row[variant] for k, row in rows.items()}
                    print(variant, "gas for successful calls",
                          sum(result["gas"][k] for k in rows if rows[k]["success"]))
        sender = rpc.call("eth_accounts")[0]
        for name, code, expected in (("reference", ref["creation"], 0), ("previous", original, 1),
                                     ("strict", candidate["creation"], 0)):
            tx = {"from": sender, "data": code, "value": "0x1", "gas": hex(8_000_000)}
            if not expected:
                assert rpc.query(tx) == (False, "0x"), name
            receipt = rpc.send(tx)
            assert int(receipt["status"], 16) == expected, name
            if not expected:
                assert receipt["logs"] == []
            print(name, "deployment with 1 wei", "accepted" if expected else "reverted")


if __name__ == "__main__":
    main()

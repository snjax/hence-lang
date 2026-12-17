"""Reject ambiguous call data, then independently replay a scope on a renamed contract."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from fixed_certify import certify
from fixed_pair_scope import read
from test_fixed_pair_certificate import GRANTS


def main():
    sender = "0x" + "ab"*20
    raw = {"from": sender, "data": "0x"}
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        path = folder / "calls.json"
        cases = [None, [], [0], [{}], [dict(raw, gas=0)], [dict(raw, **{"from": "0x01"})]]
        cases += [[dict(raw, data=d)] for d in ("0x0", "", "0x00 00", "0xgg", None)]
        cases += [[dict(raw, value=v)] for v in (-1, True, 1.0, 2**256, "1", "0x" + "ff"*33)]
        for bad in [json.dumps(case) for case in cases] + [
                '[{"from":"'+sender+'","data":"0x01","data":"0xff"}]']:
            path.write_text(bad)
            try:
                read(path)
            except ValueError:
                continue
            raise AssertionError(bad)
        path.write_text(json.dumps([raw, dict(raw, value="0xfF", data="0xAA")]))
        assert read(path) == [(int(sender, 16), 0, b""), (int(sender, 16), 255, b"\xaa")]
        source = folder / "Grants.lean"
        source.write_text(GRANTS)
        calls = Path(__file__).resolve().parents[1] / "examples/fixed/SharePool.calls.json"
        result = folder / "result"
        certify(source, result, None, trust="native", pair_scope=calls, allow_constructor_suffix=True)
        proof = (result/"PairScope.lean").read_text()
        assert "Batch.PairScope.Covered _root_.Grants.methods" in proof
        assert "Coverage.NoPeers _root_.Grants.methods gs" in proof
        assert "p.allowSuffix = true" in proof and "Batch.PairHistory.Total" in proof
        assert "Batch.PairHistory.Callbacks " in proof
        extra = json.loads((result/"PairScope.lean.trust.json").read_text())["additional"]
        assert any(x["name"].startswith("FormalEVM.ScopeProof.") for x in extra)
        assert all(x["provider"] == "native_decide" for x in extra)
        print(f"{len(cases)+1} invalid scopes rejected and Grants scope replayed")


if __name__ == "__main__":
    main()

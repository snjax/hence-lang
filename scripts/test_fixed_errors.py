"""Compile guarded transitions and check typed error bytes and precedence."""
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from allowance_fixture import ROOT, chain, execute, hexfile, word
import fixed_views as compiler


def exercise(rpc, package):
    sender = rpc.call("eth_accounts")[1]
    init, runtime = (hexfile(package / f"{k}.hex").hex() for k in ("creation", "runtime"))
    base = {"from": sender, "gas": hex(500_000)}
    receipt = execute(rpc, dict(base, data="0x" + init + word(12)), (True, "0x" + runtime))
    base["to"] = receipt["contractAddress"]
    tag = lambda sig: rpc.keccak(sig.encode())[:10]
    spend, remaining = tag("spend(uint256)"), tag("remaining()")
    costs = [int(receipt["gasUsed"], 16)]

    def check(data, balance, fault=None):
        tx = dict(base, data=data)
        result = execute(rpc, tx, (fault is None, "0x" if fault is None else fault))
        costs.append(int(result["gasUsed"], 16))
        assert rpc.query(dict(base, data=remaining)) == (True, "0x" + word(balance))

    def insufficient(balance, n):
        return tag("Insufficient(address,uint256,uint256)") + word(sender) + word(balance) + word(n)

    check(spend + word(0), 12, tag("Zero()"))
    check(spend + word(11), 12, tag("AboveLimit(uint256)") + word(11))
    check(spend + word(13), 12, insufficient(12, 13))  # both guards fail
    check(spend + word(10) + "abcd", 2)  # trailing bytes are allowed
    check(spend + word(3), 2, insufficient(2, 3))
    check(spend + word(2), 0)
    check(spend + word(1)[:-2], 0, "0x")
    check(tag("Zero()"), 0, "0x")
    print("SpendingLimit Cancun gas", costs, flush=True)


def mutate(src, package):
    source = compiler.prelude(src)
    for attack in ("selector", "value", "order"):
        plans = compiler.propose(source, src.stem)
        row = plans[2].rows["spend"]
        if attack == "selector":
            row["errors"]["1"]["selector"] ^= 1
        elif attack == "value":
            row["errors"]["1"]["args"][-1] = ["slot", 0]
        else:
            for key, i, j in (("tests", 1, 2), ("errors", "1", "2")):
                row[key][i], row[key][j] = row[key][j], row[key][i]
        wrong = compiler.generate_package("build", src, None, "native", src.read_text(),
                                          proposal=compiler.Proposal(src.stem, source, plans))
        assert wrong["runtime.hex"] != (package / "runtime.hex").read_text()
        assert wrong["abi.json"] == (package / "abi.json").read_text()
        try:
            compiler.replay(wrong, "native")
        except SystemExit as exc:
            errors = re.findall(r"(\w+\.lean):(\d+):\d+: error", str(exc))
            lines = wrong["Certificate.lean"].splitlines()
            if not errors or any(module != "Certificate.lean" or "replay_sequence_errors" not in lines[int(n)-1]
                                 for module, n in errors):
                raise
        else:
            raise AssertionError("accepted a changed " + attack)
        print("Rejected typed error mutation", attack, flush=True)


def check(tmp):
    src = ROOT / "examples/fixed/SpendingLimit.lean"
    package = tmp / "replay"
    compiler.run("build", src, package, "native")
    compiler.run("verify", src, package, "native")
    assert not (package / "assumptions.json").exists()
    expected = (package / "Expected.lean").read_text()
    assert "Timed.Total " in expected and "TotalWithPeers" not in expected
    abi = json.loads((package / "abi.json").read_text())
    assert [(e["name"], [i["type"] for i in e["inputs"]]) for e in abi if e["type"] == "error"] == [
        ("Insufficient", ["address", "uint256", "uint256"]), ("AboveLimit", ["uint256"]), ("Zero", [])]
    with chain.anvil() as rpc:
        exercise(rpc, package)
    mutate(src, package)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions must be enabled")
    with TemporaryDirectory() as folder:
        check(Path(folder))

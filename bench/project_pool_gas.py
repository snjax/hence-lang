"""Replay SharePool across child and parent gas boundaries on Cancun and through hence."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import project_pool as pool

pm = pool.pm


def history(package):
    pm.toolchain.activate()
    paths = tuple(package / part for part in pm.PARTS)
    abis = [json.loads((p / "abi.json").read_bytes()) for p in paths]
    oracle = list(map(json.loads, (pool.OUT / "history.jsonl").read_bytes().splitlines()))
    with pm.chain.anvil() as rpc:
        h = pm.History(rpc, paths, abis, roles=pool.ROLES)

        def send(t, gas):
            tx = {"data": t["input"], "gas": hex(gas), "from": t["from"]}
            if t["type"] == "CREATE":
                init = h.market[0] if t["role"] == "pool" else h.token[0]
                tx["data"] = "0x"+init.hex()+t["input"][2:]
            else:
                tx["to"] = t["to"]
            h.send(tx)
            return h.steps[-1]

        for t in oracle:
            if t["method"] == "seed" and t["ok"]:
                break
            assert send(t, t["gasLimit"]) == t

        assert t["index"] == 13

        def roots():
            return [rpc.call("eth_getProof", a, [], "latest")["storageHash"] for a in h.roles]

        opening = roots()
        oog = "out of gas"
        for limit, error, replies in [
            (23000, oog, []),
            (82000, "execution reverted", [None, "out of gas: not enough gas for reentrancy sentry"]),
            (91500, "execution reverted", [None, oog]),
            (121000, oog, [None, None]),
            (144812, oog, [None, None]),
            (144813, None, [None, None]),
        ]:
            q = send(t, limit)
            assert q["error"] == error and [c["error"] for c in q["children"]] == replies
            assert (h.gas[-1] < limit) == (error == "execution reverted")
            if error:
                assert not q["logs"] and roots() == opening
            else:
                assert q["logs"] == t["logs"] and all(a != b for a, b in zip(roots(), opening, strict=True))
        return h


def example(package, folder):
    h = history(package)
    rows = folder / "history.jsonl"
    gas = folder / "gas.tsv"
    rows.write_text("".join(json.dumps(t) + "\n" for t in h.steps))
    gas.write_text(pm.tsv([["index", "Pool"], *enumerate(h.gas, 1)]))
    spec = json.loads((pm.EXAMPLES / "PoolReplay.json").read_bytes())
    for key in ["client", "providers", "rules"]:
        spec[key] = str(pm.EXAMPLES / spec[key])
    spec["history"].update(file=rows.name, replay=[dict(gas=gas.name, column="Pool")])
    source = folder / "Pool.json"
    source.write_text(json.dumps(spec))
    return source


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path, help="unprofiled Pool.json project")
    args = parser.parse_args()
    with TemporaryDirectory() as temp:
        folder = Path(temp)
        source = example(args.package, folder)
        for action in ["build", "verify"]:
            subprocess.run([sys.executable, "-B", "scripts/hence_alpha.py", action, source, folder / "project",
                            "--engine", "project", "--trust", "native"], cwd=pm.liq.ROOT, check=True)
    print("SharePool child exhaustion, parent rollback and exact-budget retry checked.")


if __name__ == "__main__":
    main()

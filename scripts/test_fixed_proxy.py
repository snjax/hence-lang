"""Check an actual approval, admin switch and delegated spend on distinct Token images."""
import argparse
from contextlib import nullcontext
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import account_proxy
import fixed_proxy

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "examples/fixed/Token.lean"


def history(first, second, rpc=None):
    if rpc is None:
        cfg = account_proxy.Config(101, 0, 102, 103, 104, 100)
        spender, recipient = 105, 106
    else:
        import lake_build
        lake_build.build("Hence.EVM.CreateAddress", stdout=subprocess.DEVNULL)
        owner, admin, spender, recipient = [int(a, 16) for a in rpc.call("eth_accounts")[:4]]
        cfg = account_proxy.Config.derive(owner, admin=admin)
    addr = account_proxy.text_address

    def image(site, package):
        return dict(address=addr(site), runtime="0x" + (package / "runtime.hex").read_text().strip())

    def word(n):
        return n.to_bytes(32, "big").hex()

    def call(sender, selector, *args, value=None, fail=False):
        return {"from": addr(sender), "gas": 200000,
                "data": "0x" + selector + "".join(map(word, args)),
                "exit": "reverted" if fail else "returned",
                "output": "0x" + (word(value) if value is not None else "")}

    doc = dict(proxy=dict(address=addr(cfg.proxy), runtime="0x" + cfg.runtime(wide=True).hex()),
               admin=addr(cfg.admin), first=image(cfg.first, first), second=image(cfg.second, second),
               creation={"from": addr(cfg.sender), "gas": 3000000, "data": "0x" + word(1000)},
               calls=[call(cfg.sender, "095ea7b3", spender, 37, value=1),
                      call(spender, "d55ec697", fail=True),
                      call(cfg.admin, "d55ec697"),
                      call(spender, "dd62ed3e", cfg.sender, spender, value=37),
                      call(spender, "23b872dd", cfg.sender, recipient, 10, value=1),
                      call(spender, "dd62ed3e", cfg.sender, spender, value=27)])
    assert doc["first"]["runtime"] != doc["second"]["runtime"]
    if rpc is not None:
        start = 4_000_000_000  # Keep the Lean request deterministic across fresh nodes.
        doc["creation"]["nonce"] = cfg.nonce
        for i, key in enumerate(("first", "second")):
            doc[key]["creation"] = dict(timestamp=start - 2 + i, data="0x" + word(1111 * (i + 1)))
        for i, row in enumerate([doc["creation"], *doc["calls"]]):
            row["timestamp"] = start + i
    return doc


def on_chain(rpc, doc, first, second, init):
    """Run all three CREATEs with consecutive nonces and check delegated storage ownership."""
    from run import intrinsic
    creator = doc["creation"]
    owner = creator["from"]
    proxy = doc["proxy"]["address"]
    base = int(owner, 16) + 1

    def cell(address, key):
        return int(rpc.call("eth_getStorageAt", address, hex(key), "latest"), 16)

    for role, package in (("first", first), ("second", second), ("proxy", None)):
        req = creator if package is None else doc[role]["creation"]
        rpc.call("evm_setNextBlockTimestamp", req["timestamp"])
        code = init.hex() if package is None else (package / "creation.hex").read_text().strip() + req["data"][2:]
        receipt = rpc.send({"from": owner, "data": "0x" + code, "gas": hex(creator["gas"])})
        addr = doc[role]["address"]
        assert receipt["status"] == "0x1" and receipt["contractAddress"] == addr
        assert rpc.call("eth_getCode", addr, "latest") == doc[role]["runtime"]
        assert cell(addr, base) == int(req["data"], 16)
        block = rpc.call("eth_getBlockByHash", receipt["blockHash"], False)
        assert int(block["timestamp"], 16) == req["timestamp"]

    tag = 2**256 - 1
    assert cell(proxy, tag) == 0
    for i, row in enumerate(doc["calls"]):
        rpc.call("evm_setNextBlockTimestamp", row["timestamp"])
        budget = row["gas"] + intrinsic(bytes.fromhex(row["data"][2:]))
        receipt = rpc.send({"from": row["from"], "data": row["data"], "gas": hex(budget), "to": proxy})
        assert receipt["status"] == ("0x1" if row["exit"] == "returned" else "0x0")
        block = rpc.call("eth_getBlockByHash", receipt["blockHash"], False)
        assert int(block["timestamp"], 16) == row["timestamp"]
        assert [log["address"] for log in receipt["logs"]] == ([proxy] if i in (0, 4) else [])
        assert cell(proxy, tag) == int(i >= 2)
        trace = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
        assert trace.get("output", "0x") == row["output"]
        if row["data"] == "0xd55ec697":
            assert not trace.get("calls")
        else:
            child, = trace["calls"]
            target = doc["first" if i == 0 else "second"]["address"]
            assert (child["type"], child["from"], child["to"]) == ("DELEGATECALL", proxy, target)
            assert child["input"] == row["data"]
    assert cell(proxy, base) == 990
    assert cell(doc["first"]["address"], base) == 1111
    assert cell(doc["second"]["address"], base) == 2222
    print("Anvil verified three CREATEs, admin rejection, transition, outputs and delegated balances.")


def mutations(program):
    # Replay the same executable obligation without regenerating both
    # bytecode proofs for each negative case. Reuse the certified rows.
    expected, marker, proof = program.partition("\nend Hence.Request\n")
    assert marker
    names = {}
    for version in ("Earlier", "Later"):
        scoped = proof.split(f"namespace Hence.{version}\n")[1].split(f"end Hence.{version}")[0]
        for field in ("pairReadIds", "pairWriteIds"):
            names[version + field] = scoped.split(f"def {field} : List Nat := ", 1)[1].splitlines()[0]
    indices = " ".join(names.values())
    plan = proof.split("def creationPlan : ", 1)[1].split("def router :", 1)[0]
    cases = expected + marker + f"""
namespace Hence.Request
open IR.Auto.Batch
def creationPlan : {plan}
def runWrapper (wrapper : EVM.Bytes) (s : PairProxy.Scenario) :=
  PairProxy.test s wrapper EarlierImage LaterImage creationPlan
    EarlierDSL.Token.methods LaterDSL.Token.methods {indices}
def runProxy := runWrapper proxyInit
def sc := proxyScenario
example : runProxy sc = true := by native_decide
example : runWrapper EarlierInit sc = false := by native_decide
-- A different credit base leaves the allowance test intact but must still
-- fail the independent constructor check against the original layout.
example : runWrapper (proxyInit.set 35 2) sc = false := by native_decide
example : runProxy {{sc with first := sc.second}} = false := by native_decide
example : runProxy {{sc with second := sc.first}} = false := by native_decide
example : runProxy {{sc with proxy := sc.proxy ++ [0]}} = false := by native_decide
example : runProxy {{sc with data := []}} = false := by native_decide
example : runProxy {{sc with expected := sc.expected.set 5 (.returned (EVM.write 32 28))}} = false :=
  by native_decide
-- The only admin request now comes from the spender. Correctly predicting
-- its revert cannot certify a transition. Both versions have the same ABI.
example : runProxy {{sc with
    calls := sc.calls.set 2 (sc.calls.get ⟨1,by decide⟩)
    expected := sc.expected.set 2 (.reverted [])}} = false := by native_decide
end Hence.Request
"""
    if "def proxyLaunch :" in expected:
        cases += """
namespace Hence.Request
open IR.Auto.Batch
def launches (l : PairProxy.Launch) (a b : EVM.Bytes) :=
  l.prepare sc a b
example : (launches proxyLaunch EarlierInit LaterInit).any (fun ledger =>
    ledger.state.current sc.config.first 0 == 1111 &&
    ledger.state.current sc.config.second 0 == 2222 &&
    ledger.state.current sc.request.addr 0 == 0 &&
    ledger.nonce sc.request.sender == 3) = true := by native_decide
example : (launches {proxyLaunch with nonce := 1} EarlierInit LaterInit).isNone = true :=
  by native_decide
example : (launches proxyLaunch LaterInit EarlierInit).isNone = true := by native_decide
example : (launches {proxyLaunch with first := {proxyLaunch.first with data := []}}
    EarlierInit LaterInit).isNone = true := by native_decide
example : (launches {proxyLaunch with second := {proxyLaunch.second with gas := 0}}
    EarlierInit LaterInit).isNone = true := by native_decide
end Hence.Request
"""
    result = subprocess.run(["lake", "env", "lean", "--trust=0", "--stdin"], input=cases,
                            cwd=ROOT, text=True, stdout=subprocess.PIPE)
    if result.returncode:
        raise AssertionError(result.stdout)


def run(folder, packages=None, rpc=None):
    if packages:
        first, second = (path.resolve(strict=True) for path in packages)
    else:
        first, second = folder / "first", folder / "second"
        for dest, options in ((first, []), (second, ["--zero-transfer-percent", "20", "--expected-calls", "100"])):
            subprocess.run([sys.executable, "-B", "scripts/hence_alpha.py", "build", SOURCE, dest, "--engine", "fixed",
                            "--trust", "native", *options], cwd=ROOT, check=True)
    doc = history(first, second, rpc)
    request = folder / "history.json"
    invalid = [dict(doc, admin=doc["proxy"]["address"]), dict(doc, calls=[]),
               dict(doc, calls=[dict(doc["calls"][0], value=1)]),
               dict(doc, creation=dict(doc["creation"], nonce=2**64-3))]
    if rpc is None:
        invalid.append(dict(doc, first=dict(doc["first"], creation={})))
    else:
        invalid.append(dict(doc, calls=[dict(doc["calls"][0], timestamp=1)]))
    for bad in invalid:
        request.write_text(json.dumps(bad))
        try:
            fixed_proxy.Proxy(request, "native")
        except ValueError:
            pass
        else:
            raise AssertionError("malformed proxy request accepted")
    request.write_text(json.dumps(doc))
    out = folder / "Switch.lean"
    deploy = folder / "init.hex"
    subprocess.run([sys.executable, "-B", "scripts/hence_alpha.py", "upgrade", SOURCE, first, SOURCE, second,
                    "--engine", "fixed", "--trust", "native", "--keep-behavior",
                    "--proxy", request, "--proxy-init", deploy, "--out", out], cwd=ROOT, check=True)
    audit = json.loads(out.with_suffix(".lean.trust.json").read_text())
    assert any(r["name"].startswith("Hence.FixedUpgrade.proxyChecked.") for r in audit["additional"])
    program = out.read_text()
    delivery = program.split("def Delivery : Prop :=", 1)[1].split("#eval", 1)[0]
    for version in ("Earlier", "Later"):
        assert (f"IR.FixedEntry.TailIndependent {version}Image "
                f"(_root_.{version}DSL.{SOURCE.stem}.methods.map DSL.Fixed.Endpoint.header)") in delivery
    assert "PairProxy.Delivered proxyScenario proxyInit pE" in program
    assert "PairProxy.Universal proxyScenario.config proxyInit pE" in program
    assert "PairProxy.Delivered.generalize" in program
    assert program.count("by verify_proxy_replies") == 2
    init = bytes.fromhex(deploy.read_text())
    wrapper = bytes(json.loads(program.split("def proxyInit : EVM.Bytes := ", 1)[1].splitlines()[0]))
    assert init == wrapper + bytes.fromhex(doc["creation"]["data"][2:])
    assert wrapper.endswith(bytes.fromhex(doc["proxy"]["runtime"][2:]))
    assert wrapper[34:39] == bytes.fromhex("6001330155")
    assert "PairHistory.Upgrade " in program and "Timed.KeepsBehavior projectState" in program
    assert ("proxyLaunch.Checked proxyScenario EarlierInit LaterInit" in program) == (rpc is not None)
    if rpc is not None:
        on_chain(rpc, doc, first, second, init)
    mutations(program)
    print("Rejected wrong constructor, credit base, both swapped images, altered proxy, "
          "missing constructor data, wrong output and no upgrade.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions must be enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packages", type=Path, nargs=2, metavar=("FIRST", "SECOND"),
                        help="reuse and reverify two distinct native Fixed Token packages")
    parser.add_argument("--anvil", action="store_true", help="run the same history on a fresh Cancun node")
    args = parser.parse_args()
    if args.anvil:
        from allowance_fixture import chain
    with TemporaryDirectory() as tmp, (chain.anvil() if args.anvil else nullcontext()) as node:
        run(Path(tmp), args.packages, node)

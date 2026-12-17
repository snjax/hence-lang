"""Check an actual approval, admin switch and delegated spend on distinct Token images."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import account_proxy
import fixed_proxy

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "examples/fixed/Token.lean"


def history(first, second):
    cfg = account_proxy.Config(101, 0, 102, 103, 104, 100)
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
               calls=[call(101, "095ea7b3", 105, 37, value=1),
                      call(105, "d55ec697", fail=True),
                      call(102, "d55ec697"),
                      call(105, "dd62ed3e", 101, 105, value=37),
                      call(105, "23b872dd", 101, 106, 10, value=1),
                      call(105, "dd62ed3e", 101, 105, value=27)])
    assert doc["first"]["runtime"] != doc["second"]["runtime"]
    return doc


def mutations(program):
    # Replay the same executable obligation without regenerating both
    # bytecode proofs for each negative case. Reuse the certified rows.
    expected, marker, proof = program.partition("\nend FormalEVM.Request\n")
    assert marker
    names = {}
    for version in ("Earlier", "Later"):
        scoped = proof.split(f"namespace FormalEVM.{version}\n")[1].split(f"end FormalEVM.{version}")[0]
        for field in ("pairReadIds", "pairWriteIds"):
            names[version + field] = scoped.split(f"def {field} : List Nat := ", 1)[1].splitlines()[0]
    indices = " ".join(names.values())
    plan = proof.split("def creationPlan : ", 1)[1].split("def router :", 1)[0]
    cases = expected + marker + f"""
namespace FormalEVM.Request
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
end FormalEVM.Request
"""
    result = subprocess.run(["lake", "env", "lean", "--trust=0", "--stdin"], input=cases,
                            cwd=ROOT, text=True, stdout=subprocess.PIPE)
    if result.returncode:
        raise AssertionError(result.stdout)


def run(folder, packages=None):
    if packages:
        first, second = (path.resolve(strict=True) for path in packages)
    else:
        first, second = folder / "first", folder / "second"
        for dest, options in ((first, []), (second, ["--zero-transfer-percent", "20", "--expected-calls", "100"])):
            subprocess.run([sys.executable, "-B", "scripts/fem.py", "build", SOURCE, dest, "--engine", "fixed",
                            "--trust", "native", *options], cwd=ROOT, check=True)
    doc = history(first, second)
    request = folder / "history.json"
    for bad in ({**doc, "admin": doc["proxy"]["address"]}, {**doc, "calls": []},
                {**doc, "calls": [{**doc["calls"][0], "value": 1}]}):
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
    subprocess.run([sys.executable, "-B", "scripts/fem.py", "upgrade", SOURCE, first, SOURCE, second,
                    "--engine", "fixed", "--trust", "native", "--keep-behavior",
                    "--proxy", request, "--proxy-init", deploy, "--out", out], cwd=ROOT, check=True)
    audit = json.loads(out.with_suffix(".lean.trust.json").read_text())
    assert any(r["name"].startswith("FormalEVM.FixedUpgrade.proxyChecked.") for r in audit["additional"])
    program = out.read_text()
    assert "PairProxy.Delivered proxyScenario proxyInit pE" in program
    init = bytes.fromhex(deploy.read_text())
    wrapper = bytes(json.loads(program.split("def proxyInit : EVM.Bytes := ", 1)[1].splitlines()[0]))
    assert init == wrapper + bytes.fromhex(doc["creation"]["data"][2:])
    assert wrapper.endswith(bytes.fromhex(doc["proxy"]["runtime"][2:]))
    assert wrapper[34:39] == bytes.fromhex("6001330155")
    assert "PairHistory.Upgrade " in program and "Timed.KeepsBehavior projectState" in program
    mutations(program)
    print("Rejected wrong constructor, credit base, both swapped images, altered proxy, "
          "missing constructor data, wrong output and no upgrade.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions must be enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packages", type=Path, nargs=2, metavar=("FIRST", "SECOND"),
                        help="reuse and reverify two distinct native Fixed Token packages")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        run(Path(tmp), args.packages)

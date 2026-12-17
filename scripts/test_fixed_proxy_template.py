"""Certify a local pair proxy with no example constructor arguments or calls."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import account_proxy
import fixed_proxy
from test_fixed_proxy import ROOT, SOURCE


def mutations(program):
    # Recheck the constructor binding independently of the package proofs.
    expected, marker, proof = program.partition("\nend FormalEVM.Request\n")
    assert marker
    plan = proof.split("def creationPlan : ", 1)[1].split("def router :", 1)[0]
    cases = expected + marker + f"""
namespace FormalEVM.Request
open IR.Auto.Batch World.Execution
def creationPlan : {plan}
def accepts (d : Proof.Account.Proxy.Config) (wrapper : EVM.Bytes) :=
  PairProxy.checkTemplate d wrapper creationPlan EarlierDSL.Token.methods LaterDSL.Token.methods
def cfg := proxyConfig
example : accepts cfg proxyInit = true := by native_decide
example : accepts cfg EarlierInit = false := by native_decide
example : accepts cfg (proxyInit.set 35 2) = false := by native_decide
example : accepts cfg (proxyInit ++ [0]) = false := by native_decide
example : accepts {{cfg with admin := 123}} proxyInit = false := by native_decide
example : accepts {{cfg with first := cfg.second, second := cfg.first}} proxyInit = false :=
  by native_decide
-- Even a runtime which matches its bad configuration must fail.
def matching (d : Proof.Account.Proxy.Config) :=
  accepts d (proxyInit.take (proxyInit.length - cfg.runtime.length) ++ d.runtime)
example : matching cfg = true := by native_decide
example : matching {{cfg with second := cfg.first}} = false := by native_decide
example : matching {{cfg with admin := 10}} = false := by native_decide
open DSL.Fixed
def clash : Endpoint Unit := query "upgrade" [] .uint fun _ _ => show Flow Nat from pure 0
example : PairProxy.checkTemplate cfg proxyInit creationPlan [clash] LaterDSL.Token.methods = false :=
  by native_decide
example : PairProxy.checkTemplate cfg proxyInit creationPlan EarlierDSL.Token.methods [clash] = false :=
  by native_decide

def balance (sender : World.Address) (arguments : EVM.Bytes) : Option Nat :=
  match Creation.run (proxyInit ++ arguments) ⟨0,sender,100,0,3000000,[]⟩ with
  | .created code state _ =>
    if code == cfg.runtime && state.current (2^256-1) == 0 then some (state.current (1+sender.val))
    else none
  | _ => none

example : balance 101 (EVM.write 32 0) = some 0 := by native_decide
example : balance 105 (EVM.write 32 777) = some 777 := by native_decide
example : balance 106 [] = none := by native_decide
end FormalEVM.Request
"""
    checked = subprocess.run(["lake", "env", "lean", "--trust=0", "--stdin"], input=cases,
                             cwd=ROOT, text=True, stdout=subprocess.PIPE)
    if checked.returncode:
        raise AssertionError(checked.stdout)


def run(folder, first, second):
    # Exercise a negative implementation address delta as well.
    roles = list(map(account_proxy.text_address, (102, 104, 103)))
    for bad in ([roles[0], roles[0], roles[2]], [roles[0], roles[1], roles[1]],
                [*roles[:2], account_proxy.text_address(10)], ["0x66", *roles[1:]]):
        try:
            fixed_proxy.Template(bad, "native")
        except ValueError:
            pass
        else:
            raise AssertionError("malformed template accepted")

    out, deploy = folder / "Template.lean", folder / "init.hex"
    cmd = [sys.executable, "-B", "scripts/fem.py", "upgrade", SOURCE, first.resolve(), SOURCE,
           second.resolve(), "--engine", "fixed", "--trust", "native", "--keep-behavior",
           "--proxy-config", *roles, "--proxy-init", deploy, "--out", out]
    conflict = subprocess.run([*cmd, "--proxy", folder / "history.json"], cwd=ROOT, text=True,
                              capture_output=True)
    assert conflict.returncode and "--proxy-config" in conflict.stderr and not out.exists()
    subprocess.run(cmd, cwd=ROOT, check=True)
    audit = json.loads(out.with_suffix(".lean.trust.json").read_text())
    assert any(r["name"].startswith("FormalEVM.FixedUpgrade.templateChecked.") for r in audit["additional"])
    program = out.read_text()
    assert "PairProxy.Template proxyConfig proxyInit pE" in program
    assert "PairProxy.Scenario" not in program and "proxyScenario" not in program
    assert program.count("by verify_proxy_replies") == 2
    assert "PairHistory.Upgrade " in program and "Timed.KeepsBehavior projectState" in program
    wrapper = bytes(json.loads(program.split("def proxyInit : EVM.Bytes := ", 1)[1].splitlines()[0]))
    assert bytes.fromhex(deploy.read_text()) == wrapper
    assert wrapper.endswith(account_proxy.Config.runtime_for(102, 104, 103, wide=True))
    assert wrapper[34:39] == bytes.fromhex("6001330155")
    mutations(program)
    print("Checked proxy template for two deployers and supplies. Rejected wrong bytes, roles and suffix.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions must be enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packages", type=Path, nargs=2, required=True, metavar=("FIRST", "SECOND"),
                        help="reuse and reverify two native Fixed Token packages")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        run(Path(tmp), *args.packages)

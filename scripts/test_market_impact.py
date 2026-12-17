"""Check Market invalidation after a fee edit, optionally on a warm Lake build."""
import argparse
import re
import subprocess

import market_impact as m
from verify import ALLOWED
from test_market_imports import imports


FIRST = "FormalEVM.IR.Auto.ServiceFirstIssue"
PATH = "FormalEVM.IR.Auto.ServiceLiquidityPath"
WRITES = "FormalEVM.Market.Liquidity.Seed"
FEE = "FormalEVM.DSL.Exchange.Fee"
BASE = "FormalEVM.DSL.Exchange.Source"
TOKENS = "FormalEVM.DSL.Exchange.ActionTokens"
FULL = "FormalEVM.DSL.Exchange.Full"
ACTIONS = m.market_fee.TEMPLATE.with_name("ExchangeActions.fem")


def graph():
    targets = m.dependencies(m.DEFAULT)
    assert set(targets) == {"FormalEVM." + name for target in m.DEFAULT
                            for name in imports(target.removeprefix("FormalEVM."))}
    roots = m.consumers(m.market_fee.TEMPLATE)
    assert roots == {FEE, BASE}
    assert m.consumers(m.market_fee.TEMPLATE.with_name("LiquidityToken.fem")) == {"FormalEVM.DSL.LP.Source"}
    assert m.consumers(ACTIONS) == {TOKENS}
    assert TOKENS in m.dependencies((FULL,))
    assert not roots.intersection(m.dependencies((TOKENS,)))
    leaf = m.dependencies((FIRST,))
    assert {PATH, WRITES, "FormalEVM.LP.Layout", "FormalEVM.IR.Auto.ServiceCollector"} <= leaf.keys()
    assert not m.impact(leaf, roots, {}, 5)["affected"]
    assert FIRST in targets and roots <= targets.keys()
    assert m.impact(targets, {WRITES}, {FIRST: 1}, 1)["sampled"] == 1
    print(f'{len(leaf)} modules independent of fee in first issuance. '
          f'{m.impact(targets, roots, {}, 5)["affected"]} of {len(targets)} depend on fee inputs.')


def profile():
    examples = (f"[1/4] Replayed {FIRST} (0.5s)\n"
                f"\x1b[32m✔ [ 2/4] Built {PATH} (234ms)\x1b[0m\n"
                f"[3/4] Built {WRITES}:c.o (2s)\n"
                f"[4/4] Built {FEE} (1.5s)\n")
    assert m.timings(examples) == {PATH: 234, FEE: 1500}
    # B contributes its time to D, but removing B would not save D or F.
    dag = dict(A=set(), B={"A"}, C={"A"}, D={"B", "C"}, E={"B"}, F={"D"})
    observed = dict(A=1, B=3, C=2, D=5, E=1, F=7)
    costs = m.impact(dag, {"A"}, observed, 6)
    assert costs["criticalPath"] == list("ABDF") and costs["criticalMs"] == 16
    assert costs["moduleMs"] == 19 and costs["sampled"] == 6
    assert {n["module"]: n["dominatedMs"] for n in costs["slowest"]} == dict(
        A=19, B=4, C=2, D=12, E=1, F=7)
    multiple = m.impact(dag, {"C", "B"}, {"A": 100, "C": 5, "F": 9}, 1)
    assert multiple["sampled"] == 2 and multiple["othersBuilt"] == ["A"]
    assert multiple["criticalMs"] == 14 and multiple["affected"] == 5


def outdated(root, target, expected):
    stale = subprocess.run(["lake", "--no-build", "build", target], cwd=root,
                           capture_output=True, text=True)
    message = stale.stdout + stale.stderr
    assert stale.returncode and expected in message and "out-of-date" in message, message


def reprice():
    targets = (FIRST, PATH, FEE)
    with m.repriced(targets, (998, 1000)) as root:
        built, elapsed = m.rebuild(root, targets)
        assert set(built) == {FEE}, built
        print(f"998/1000 in {elapsed} ms. Built {built}.")
        src = root.joinpath(*WRITES.split(".")).with_suffix(".lean")
        text = src.read_text()
        assert text.count("priced 6") == 1
        src.write_text(text.replace("priced 6", "priced 7"))
        outdated(root, FIRST, WRITES)


def stages():
    targets = (FULL,)
    with m.repriced(targets, (998, 1000)) as root:
        built, elapsed = m.rebuild(root, targets)
        assert {FEE, BASE, FULL} <= built.keys() and TOKENS not in built, built
        print(f"998/1000 in {elapsed} ms. Built {built}.")
        proof = """
import FormalEVM.DSL.Exchange.Full
open FormalEVM.DSL
example : Source.Translation Exchange.raw Exchange.program Exchange.imports := Exchange.translated
example : Service.Translation Exchange.Full.raw Exchange.Full.imports Exchange.Full.program :=
  Exchange.Full.translated
#print axioms FormalEVM.DSL.Exchange.Full.translated
#print axioms FormalEVM.DSL.Exchange.translated
#guard decide ((Source.tokenize Exchange.Full.raw).toOption ≠ some (Exchange.Full.tokens.drop 1))
def detached : Source.Expansion := (Exchange.expansion.1, Exchange.expansion.2.1, [])
#guard decide ((Source.elaborate Exchange.raw Exchange.imports).toOption ≠ some detached)
"""
        run = subprocess.run(["lake", "env", "lean", "--trust=0", "--stdin"], cwd=root,
                             capture_output=True, text=True, input=proof)
        message = run.stdout + run.stderr
        axioms = re.findall(r"depends on axioms: \[([^\]]*)\]", message)
        assert not run.returncode and len(axioms) == 2, message
        assert all(set(names.split(", ")) <= ALLOWED for names in axioms), message
        src = root / ACTIONS
        text = src.read_text()
        original = "let amount = msg.value * reserve / eth + 1"
        assert text.count(original) == 1
        src.write_text(text.replace(original, original[:-1] + "2"))
        outdated(root, FULL, TOKENS)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", action="store_true")
    parser.add_argument("--stages", action="store_true", help="Check warm Exchange.Full and invalidate action tokens")
    args = parser.parse_args()
    graph()
    profile()
    if args.lake:
        reprice()
    if args.stages:
        stages()

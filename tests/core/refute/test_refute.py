#!/usr/bin/env python3
"""Look for histories that break statements (Hence/Core/Refute). The false ones have to fall, with a theorem that says so.
For the true ones nothing may be found, and a history with one wrong number may not be accepted.
Run after `lake build Hence.Core.Refute.Command Hence.Core.Spec.Import` and `scripts/core_native.py --only`.
Usage: test_refute.py [NAME]... [--jobs N]"""
import argparse, os, re, subprocess, sys, tempfile, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SOURCES = {name: f"tests/core/refute/{name}.hence" for name in ("FairPool","BadPool","GrossPool","OpenVault","HarborLimits","QuayMarket")}
SOURCES["OneVirtualShare"] = "tests/core/theorems/OneVirtualShare.hence"
# The statement, the contract, and whether it is false. One thread with a fixed seed takes the same way every time, so only the
# time depends on the machine. These seeds were quick in a measurement. A change of the search can need others.
SEEDS = {"Covered":11,"Helps":14,"Lasts":4}
CASES = [("NoArbitrage","BadPool",True),("NoArbitrage","GrossPool",True),("NoArbitrage","FairPool",False),
         ("OneVictim","OpenVault",True),("OneVictim","OneVirtualShare",False),("NoInflation","OneVirtualShare",True),
         ("Covered","HarborLimits",True),("Helps","HarborLimits",True),("Lasts","QuayMarket",True),("Principal","QuayMarket",False)]
AXIOMS = {"propext","Classical.choice","Quot.sound"}

def lean(text):
    native = sorted((ROOT/".lake/build/native").glob("core-*.so"))
    with tempfile.NamedTemporaryFile("w",suffix=".lean") as f:
        f.write((HERE/"Words.lean").read_text()+(HERE/"Statements.lean").read_text()+text); f.flush()
        run = subprocess.run(["lake","env","lean",*(f"--load-dynlib={x}" for x in native[-1:]),f.name],cwd=ROOT,capture_output=True,text=True,timeout=200)
    return run.returncode, run.stdout+run.stderr

def case(statement, contract, false):
    code, out = lean(f'hence_import C from "{SOURCES[contract]}"\nset_option hence.refute.jobs 1\nset_option hence.refute.seed {SEEDS.get(statement,1)}\nset_option hence.refute.seconds {120 if false else 8}\n'
                     f"refute refutation : {statement} C\n"+("#print axioms refutation\n#check (refutation : ¬ "+statement+" C)\n"
                     '#eval s!"accepted {refutation.story.good C}, altered {(refutation.story.altered.filter (·.good C)).length} of {refutation.story.altered.length}"\n' if false else ""))
    if not false: return code == 0 and "No counterexample was found" in out, out
    axioms = re.search(r"depends on axioms: \[(.*?)\]",out,re.S)
    # Only the compiled check of the history comes on top of Lean's own axioms.
    extra = {x.strip() for x in axioms[1].split(",")}-AXIOMS if axioms else {"none printed"}
    altered = re.search(r"accepted true, altered 0 of ([1-9]\d*)",out)
    return code == 0 and all("native_decide" in x or x == "Lean.ofReduceBool" for x in extra) and bool(altered) and "broken:" in out, out

def premises():
    code, out = lean(f'hence_import C from "{SOURCES["OneVirtualShare"]}"\nset_option hence.refute.seconds 5\nmeets NoInflation C\nmeets Never C\n')
    return code == 0 and out.count("the premises can be met") == 1 and out.count("no history was found that meets the premises") == 1, out

p = argparse.ArgumentParser(description=__doc__,formatter_class=argparse.RawDescriptionHelpFormatter)
p.add_argument("names",nargs="*"); p.add_argument("--jobs",type=int,default=2)
a = p.parse_args()
tests = [(f"{s} {c}",lambda x=(s,c,f): case(*x)) for s,c,f in CASES]+[("premises",premises)]
tests = [t for t in tests if not a.names or any(n in t[0] for n in a.names)]
def run(t):
    start = time.time(); ok, out = t[1](); return t[0], ok, time.time()-start, out
bad = 0
with ThreadPoolExecutor(a.jobs) as pool:
    for name, ok, took, out in pool.map(run,tests):
        print(f"{'ok  ' if ok else 'FAIL'} {name}, {took:.0f} s",flush=True)
        if not ok: bad += 1; print(out[:3000])
sys.exit(1 if bad or not tests else 0)

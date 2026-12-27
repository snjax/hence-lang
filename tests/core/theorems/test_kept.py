#!/usr/bin/env python3
"""Do the methods of a contract keep its invariants (Hence/Core/Theory/Kept.lean)? A theorem about histories is silent about a
call that breaks one, so the report on a theorem rests on this answer. Run after `lake build Hence.Core.Theory.Kept` and
`scripts/core_native.py --only`. Usage: test_kept.py [NAME]... [--jobs N]"""
import argparse, json, re, subprocess, sys, tempfile, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0,str(ROOT/"scripts"))
import core_solvers
core_solvers.find()
# What stays open: a method and the text of the rule. Nothing means that all is kept.
CASES = {"TokenVault": set(), "ProductPool": set(), "CurvePool": set(),
         "HiddenLoss": {("buyApples(uint256)","nondecreasing"),("buyApples(uint256)","pearStock == 0 || appleStock > 0")},
         "ProductPoolRoundedUp": {("back(uint256)","y == 0 || x > 0")},
         # Two rules that are false together. Each one follows from the other, so trying them one by one shows nothing.
         "Twins": {("raise(uint256)","a <= 5"),("raise(uint256)","b <= 5")}}
SURE = {"TokenVault","ProductPool","CurvePool","Apart"}
# Two updates may meet in one entry of a table. In Apart a require excludes it, in Swapped one client can stand for both.
CASES |= {"Apart": set(), "Swapped": set()}
MEET = {"Swapped": ["swap(address,address)","blind(address,address)"]}
# Here a `?` in the state gets its value from the rule, so leaving the rules out says nothing about it.
CASES["Filled"] = {("step(uint256)","x + y <= 100")}
UNCLEAR = {"Filled": ["step(uint256)"]}
# One call breaks a rule, each time in another way: a sum without its total, one field of a record, a write before, after and inside a
# window, a loop, a transition, a number found with `?`, the creation. The proof must stop at exactly this entry.
BROKEN = {"After": ("f(address)","a <= b"), "Before": ("f(address,uint256)","a <= b"), "Inside": ("g(uint256)","a <= b"),
          "Later": ("f(address)","a == b"), "Two": ("f(address)","a <= b"), "Window": ("g(uint256)","a <= b"),
          "Birth": ("constructor","1 <= a"), "Branch": ("f(uint256)","a <= b"), "Field": ("f(uint256,uint256)","r.n <= r.most"),
          "Hole": ("f(uint256)","a <= 5"), "Loop": ("f(uint256)","n[k] <= most"), "Move": ("f(uint256)","sum(Holder.units) == total"),
          "SumOnly": ("f(uint256)","sum(Row.n) == total"), "TotalOnly": ("f()","sum(Row.n) == total")}
CASES |= {f"broken/{x}": {row} for x,row in BROKEN.items()}
# Here only g breaks a rule. f writes a `?`, and without the rules nothing is known about its value.
CASES["broken/Solved"] = {("g(uint256)","total <= cap"),("f(uint256)","total <= cap"),("f(uint256)","sum(Row.n) == total")}
UNCLEAR["broken/Solved"] = ["f(uint256)"]
STANDARD = {"propext","Classical.choice","Quot.sound"}
TWINS = """contract Twins {
  state a, b: uint256
  invariant a == b
  invariant a <= 5
  invariant b <= 5
  external raise(n: UInt) {
    a = n
    b = n
  }
}
"""

def case(name, folder):
    folder = Path(folder)/name.replace("/","_"); folder.mkdir()
    source = HERE/f"{name}.hence" if name != "Twins" else folder/"Twins.hence"
    if name == "Twins": source.write_text(TWINS)
    lines = source.read_text().splitlines()
    engine = sorted((ROOT/".lake/build/native").glob("core-*.so"),key=lambda p: p.stat().st_mtime)
    # The shares are files of their own, compiled at the same time. The last file joins them to one theorem.
    def lean(module, text):
        (folder/f"{module}.lean").write_text(text)
        run = subprocess.run(["lake","env","sh","-c",'LEAN_PATH="$LEAN_PATH:$1" && export LEAN_PATH && shift && exec lean "$@"',"sh",folder,
            *(f"--load-dynlib={x}" for x in engine[-1:]),"-R",folder,"-o",folder/f"{module}.olean",folder/f"{module}.lean"],
            cwd=ROOT,capture_output=True,text=True,timeout=200)
        return run.stdout+run.stderr
    out = lean("Source",f'import Hence.Core.Theory.Import\nhence_import {re.findall(r"^contract (\w+)",source.read_text(),re.M)[-1]} as C from "{source}"\n')
    share = lambda k: lean(f"Share{k}",f"import Source\nimport Hence.Core.Theory.Kept\nhence_keeps {k} of 2 C.spec\n")
    with ThreadPoolExecutor(2) as pool: out += "".join(pool.map(share,(1,2)))
    out += lean("All","import Share1\nimport Share2\nimport Hence.Core.Theory.Kept\nhence_sure C.spec\n")
    if name in SURE: out += lean("Use","import All\nopen Hence.Core.Spec\nexample : Sure C.spec := C.sure\n#print axioms C.sure\n")
    read = lambda word: [json.loads(x[x.index(word)+len(word):]) for x in out.splitlines() if word in x]
    rows, joined = read("hence-kept "), read("hence-sure ")
    found = {(r["entry"],lines[o["claim"]-1].strip()) for r in rows for o in r.get("open",[])}
    fits = len(found) == len(CASES[name]) and all(any(e == f and rule in text for f,text in found) for e,rule in CASES[name])
    entries = [r["entry"] for r in rows]
    # Each entry has one answer, and one without a proof names an open rule.
    whole = bool(rows) and len(set(entries)) == len(entries) == rows[0]["entries"]
    clear = all("why" not in r and r["kept"] == (not r.get("open")) for r in rows)
    # The theorem is there exactly if every entry is kept and the source is clear. Otherwise the reason is named.
    axioms = "".join(out.split("depends on axioms: [")[1:]).split("]")[0].split(",") if name in SURE else []
    # That two updates never meet is written down with values that Lean computes natively.
    native = ("_native.native_decide.",) if name == "Apart" else ()
    known = all(a.strip() in STANDARD or a.strip().startswith(("Hence.Core._z3.",*native)) for a in axioms)
    if len(joined) != 1: one = False
    elif name in SURE: one = joined[0]["sure"] and joined[0]["theorem"] == "C.sure" and bool(axioms) and known
    else: one = not joined[0]["sure"] and set(joined[0]["missing"]) == {e for e,_ in found} and "error" not in out and \
        [x["entry"] for x in joined[0]["unclear"]] == UNCLEAR.get(name,MEET.get(name,[])) and ("blind.clear" in joined[0].get("why","")) == (name in MEET)
    return fits and whole and clear and one, out

def refused(folder):
    """A specification that is still to be parsed is refused at once. The kernel would run the parser, which takes many GB."""
    file = folder/"Parsed.lean"
    file.write_text(f"""import Hence.Core.Theory.Kept
import Hence.Core.Theory.Refuted
def spec : Hence.Core.Spec := (Hence.Core.Spec.parse {json.dumps(TWINS)}).toOption.get!
hence_keeps spec
""")
    run = subprocess.run(["lake","env","lean",file],cwd=ROOT,capture_output=True,text=True,timeout=100)
    good = "this specification is not written out" in run.stdout and "hence-kept" not in run.stdout
    print(f"{'ok' if good else 'FAILED'} a specification that is not written out"); good or print(run.stdout[:2000])
    return good

def main():
    p = argparse.ArgumentParser(description=__doc__,formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("names",nargs="*",choices=[*CASES,[]]); p.add_argument("--jobs",type=int,default=3)
    a = p.parse_args(); bad = 0
    with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(a.jobs) as pool:
        def one(name): start = time.time(); return name, *case(name,folder), time.time()-start
        for name, good, out, took in pool.map(one,a.names or CASES):
            print(f"{'ok' if good else 'FAILED'} {name} {took:.0f} s",flush=True)
            if not good: bad += 1; print(out[:3000])
        if not a.names: bad += not refused(Path(folder))
    return bad > 0

if __name__ == "__main__": sys.exit(main())

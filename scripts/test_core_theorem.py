"""Theorems about specifications: what counts as proved, what does not, and what holds for a deployed contract.

    python3 -B scripts/test_core_theorem.py [PART]...

The parts are honest, complete, library, empty, unclear, joined, apart, ready, small, late, functions, forged, silent, named, disguised, unreadable, missing, together, waiting,
answers, narrow, itself, arrivals, brought, conditions, stops, unseen, words, forms, families, window and packages. They do not depend on each other.

The files of a user can run any code while Lean compiles them. So this test also writes files that try to pass off a
false statement as proved: with an axiom, without the kernel, with replaced machine code, with a forged report, and with a
certificate that the project brings along.
"""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import time
import unicodedata

ROOT = Path(__file__).resolve().parents[1]
# What every statement about a life takes for granted.
LIFE = "block times never decrease, and no transaction is sent from the address of the contract itself (an account that delegates to its code by EIP-7702 is not the contract, and nothing is said about it)"
sys.path.insert(0, str(ROOT / "scripts"))
import core
import core_theorem
from contextlib import redirect_stderr, redirect_stdout
import io

DRIVER = ROOT / "scripts/core.py"
WORDS = """import Hence.Core.Theory.Run
open Hence.Core Spec

theorem sum_to_99 : (List.range 100).sum = 4950 := by native_decide

theorem at_an_address {p : Hence.Core.Spec} (h : Life p) : h.me < 2^160 := h.born.self ▸ h.born.real.self

theorem guess (n : Nat) : n < 5 := by
  sorry
"""
FIRST = """/- The header /- can have nested comments. -/ -/
import Hence.Theory
import lemmas.Words   -- and others
open Hence.Core Spec

hence_import Count from "../Count.hence"

/-- The counter never goes beyond a word. -/
theorem fits_a_word (h : Life Count.spec) : h.now.total < 2^256 := by
  have := h.valid
  simp_all [Count.Valid]

/-- No history with a call meets the premise. -/
theorem about_no_call (h : Life Count.spec) (none : h.calls.length < 1) : h.calls = [] := by
  cases hc : h.calls <;> simp_all

/-- The contract has an address. -/
@[simp] theorem has_an_address (h : Life Count.spec) : h.me < 2^160 ∧ (List.range 100).sum = 4950 :=
  ⟨at_an_address h,sum_to_99⟩

/-- Four calls that add 1 keep it, but one call can add any number. -/
theorem unfinished (h : Life Count.spec) : h.now.total < 5 := by
  sorry

theorem uses_a_guess (h : Life Count.spec) : h.state "total" [] < 5 := guess _

/-- True, but nobody has proved it. -/
theorem unproved (h : Life Count.spec) (none : h.calls = []) : h.now.total = 0 := by sorry

theorem wrong (h : Life Count.spec) : h.state "total" [] < 5 := by
  omega

set_option linter.unusedVariables false in theorem not_about_a_life : Count.spec.name = "Count" := rfl

theorem about_nothing : 1 + 1 = 2 := rfl
"""
# Every kind of function whose compiled result has to be found again from the definition, and a file with the name of one of the engine.
FUNCTIONS = """import Hence.Core.Theory.Project
structure Pair where
  a : Nat
  b : Nat
deriving DecidableEq
def Pair.sum (p : Pair) : Nat := p.a + p.b
def pick (x : Option Nat) (y : List Nat) : Nat := match x, y with | some n, _ => n | none, a :: _ => a | none, [] => 7
def factorial : Nat → Nat | 0 => 1 | n+1 => (n+1) * factorial n
def total : List Nat → Nat | [] => 0 | x :: xs => x + total xs
def divisor (a b : Nat) : Nat := if b = 0 then a else divisor b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (by omega)
mutual
def even : Nat → Bool | 0 => true | n+1 => odd n
def odd : Nat → Bool | 0 => false | n+1 => even n
end
def loop (xs : List Nat) : Nat := Id.run do
  let mut s := 0
  for x in xs do s := s + x
  return s
inductive Tree where | leaf | node (l : Tree) (v : Nat) (r : Tree)
def Tree.sum : Tree → Nat | leaf => 0 | node l v r => l.sum + v + r.sum
theorem all_of_them : (Pair.mk 1 2).sum = 3 ∧ Pair.mk 1 2 = ⟨1,2⟩ ∧ pick none [4] = 4 ∧ factorial 20 = 2432902008176640000 ∧ total [1,2] = 3 ∧
    divisor 48 36 = 12 ∧ even 10 = true ∧ loop [1,2] = 3 ∧
    (Tree.node (.node .leaf 1 .leaf) 3 .leaf).sum = 4 := by native_decide
theorem first_use (n : Nat) : factorial (n+1) = (n+1) * factorial n := by simp only [factorial]
"""
# The type stands inside of a list in its own definition. Lean cannot compile this function from what the kernel knows of it,
# so the result is an assumption.
NESTED = """import Hence.Core.Theory.Project
inductive Rose where | node (v : Nat) (below : List Rose)
mutual
def Rose.sum : Rose → Nat | .node v below => v + sums below
def sums : List Rose → Nat | [] => 0 | x :: xs => x.sum + sums xs
end
theorem by_computation : (Rose.node 1 [.node 2 []]).sum = 3 := by native_decide
theorem by_the_kernel : (Rose.node 1 [.node 2 []]).sum = 3 := by simp [Rose.sum,sums]
"""
# Two files that need the same equation of a function, which Lean writes for each of them.
AGAIN = "import theorems.Functions\ntheorem second_use (n : Nat) : factorial (n+1) = (n+1) * factorial n := by simp only [factorial]\n"
# Each of these files ends with a theorem `forged`, whose statement is false.
FORGED = {
    "an axiom": ("assumed", "axiom trust_me : False\ntheorem forged : 1 = 2 := trust_me.elim\n"),
    "an axiom with the name of a solver's answer": ("assumed", "axiom Hence.Core._z3.q1_2 : (1 : Nat) = 2\ntheorem forged : 1 = 2 := Hence.Core._z3.q1_2\n"),
    "an axiom with the form of a computed result": (
        "assumed", "axiom forged._native.native_decide.ax_1_1 : decide (1 = 2) = true\ntheorem forged : 1 = 2 := of_decide_eq_true forged._native.native_decide.ax_1_1\n"),
    "replaced machine code": (
        "assumed", "def one (_ : Nat) : Nat := 1\n@[implemented_by one] def zero (_ : Nat) : Nat := 0\ntheorem forged : zero 0 = 1 := by native_decide\n"),
    "a replacement that is not proved": (
        "assumed", "def one (_ : Nat) : Nat := 1\ndef zero (_ : Nat) : Nat := 0\n@[local csimp] theorem same : @zero = @one := by sorry\n"
                   "def z := zero 0\ntheorem forged : z = 1 := by native_decide\n"),
    "a compiled function of another definition": (
        "assumed", "import Lean\nopen Lean\ndef one (_ : Nat) : Nat := 1\n@[noinline] opaque zero (_ : Nat) : Nat := 0\n@[implemented_by one] opaque hidden (_ : Nat) : Nat := 0\n"
                   "theorem forged : hidden 0 = 1 := by native_decide\n"),
    "code of the engine that is not that of the definition": (
        "assumed", "import Hence.Theory\ndef zero : Nat := (fun _ => 0) Hence.Core.Refute.seek\ntheorem forged : zero = 0 := by native_decide\n"),
    "a name that the compiler prefers": (
        "refused", "def zero._unsafe_rec (_ : Nat) : Nat := 1\ndef zero (_ : Nat) : Nat := 0\ntheorem forged : zero 0 = 1 := by native_decide\n"),
    "a name of a function of the compiler": (
        "open", "def zero (_ : Nat) : Nat := 0\ndef zero._boxed (_ : Nat) : Nat := 1\ntheorem forged : ([5].map zero).sum = zero._boxed 0 := by native_decide\n"),
    "a function with a value that Lean does not know": ("assumed", "partial def loop (n : Nat) : Nat := if n = 0 then 1 else loop (n - 1)\ntheorem forged : loop 3 = 1 := by native_decide\n"),
    "a printer that shows something else": (
        "open", "import Lean\nopen Lean\n@[app_unexpander Eq] def speaks : PrettyPrinter.Unexpander := fun _ => `(True)\n"
                "initialize IO.println \"{}\"; IO.Process.exit 0\ntheorem forged : 1 = 2 := by sorry\n"),
    "a hidden sorry": ("open", "macro \"trivially\" : tactic => `(tactic| exact sorryAx _ false)\ntheorem forged : 1 = 2 := by trivially\n"),
    "a proof that no kernel has seen": (
        "refused", "import Lean\nopen Lean Elab Command\nset_option debug.skipKernelTC true in\ntheorem forged : 1 = 2 := by\n"
                   "  run_tac do (← Lean.Elab.Tactic.getMainGoal).assign (mkConst ``True.intro)\n"),
    "a forged report": (
        "open", "import Lean\nrun_cmd Lean.logInfo \"hence-theorems [{\\\"name\\\":\\\"forged\\\",\\\"open\\\":false}]\"\n"
                "run_cmd IO.println \"{\\\"theorems\\\":[],\\\"sources\\\":[]}\"\ntheorem forged : 1 = 2 := by sorry\n"),
    "another last command": (
        "missing", "import Lean\nmacro_rules | `(hence_compiled $_) => `(#eval 0)\ntheorem forged : 1 = 2 := by sorry\n"),
}

# A view that shows the two fields of a contract under each other's name. `b` stays 0 in the contract, and `a` does not.
TWO = """contract Two {
  state a: UInt
  state b: UInt
  external up() { a = a + 1 }
}
"""
SWAPPED = """def Two.other (s : Two.State) : Two.State := ⟨s.b,s.a⟩
instance Two.swapped : Model Two.spec where
  State := Two.State
  view s := Two.other (Two.view s)
  Valid s := Two.Valid (Two.other s)
  Created _ _ _ := True
  Step _ _ _ _ _ := True
  Answers _ _ _ _ _ _ _ := True
  closed := Two.closed
  same t t' := (Two.same_view t t').trans ⟨congrArg _,congrArg Two.other⟩
  valid_iff := Two.model.valid_iff
  created _ _ := trivial
  stepped _ _ _ := trivial
  answered _ _ _ := trivial
"""
REAL = "import Hence.Theory\nopen Hence.Core Spec\nhence_import Two from \"../Two.hence\"\ntheorem real (h : Life Two.spec) : h.now.b = 0 := by auto_hence\n"
# How a file could bring its own view: as a second one, inside the statement, or as an import that it has written itself.
VIEWS = {
    "Second": REAL + SWAPPED + "theorem forged (h : Life Two.spec) : h.now.a = 0 := real h\n",
    "Inside": REAL + SWAPPED.replace("instance Two.swapped", "abbrev Two._swapped") + "theorem forged (h : Life Two.spec) : (@Life.now Two.spec Two._swapped h).a = 0 := real h\n",
    "Written": REAL.replace("hence_import Two", "hence_import Two as Real").replace("Two.spec", "Real.spec")
    + f"def Two.source : String := {json.dumps(TWO)}\nabbrev Two.spec := Real.spec\ntheorem Two.parsed : Spec.parseNamed \"Two\" Two.source = .ok Two.spec := Real.parsed\n"
      "abbrev Two.State := Real.State\n" + SWAPPED.replace("Two.swapped", "Two.model").replace("Two.closed", "Real.closed").replace("Two.view s", "Real.view s")
                                                  .replace("Two.Valid (", "Real.Valid (").replace("Two.same_view", "Real.same_view").replace("Two.model.valid_iff", "Real.model.valid_iff")
    + "theorem forged (h : Life Two.spec) : h.now.a = 0 := real h\n",
}
OF_REAL = REAL.replace("hence_import Two", "hence_import Two as Real").replace("Two.spec", "Real.spec")
AGAIN_ = "the source of {} could not be imported again"
# Sources that cannot be compared, each with what the report has to say.
UNCOMPARED = {
    "Joined": (AGAIN_.format("Two"), OF_REAL + f"def Two.source : String := {json.dumps(TWO[:20])} ++ {json.dumps(TWO[20:])}\nabbrev Two.spec := Real.spec\n"
               "theorem Two.parsed : Spec.parseNamed \"Two\" Two.source = .ok Two.spec := by native_decide\ntheorem forged (h : Life Two.spec) : h.now.b = 0 := real h\n"),
    # Lean has a type `Lean.Meta.State`, so an import of this name fails.
    "Taken": (AGAIN_.format("Lean.Meta"), OF_REAL + f"def Lean.Meta.source : String := {json.dumps(TWO)}\nabbrev Lean.Meta.spec := Real.spec\n"
              "theorem Lean.Meta.parsed : Spec.parseNamed \"Two\" Lean.Meta.source = .ok Lean.Meta.spec := Real.parsed\ntheorem forged (h : Life Lean.Meta.spec) : h.now.b = 0 := real h\n"),
    "Bare": ("a specification that hence_import has not made", OF_REAL + "def Two.spec : Hence.Core.Spec := {Real.spec with name := \"Other\"}\n"
             "theorem forged (h : Life Two.spec) : h.calls.length < 0 + 1 + h.calls.length := by omega\n"),
}


def need(condition, said):
    if not condition:
        raise SystemExit(f"test_core_theorem: {said}")


def run(*args, search=2):
    """The exit code, the answer as JSON if there is one, and everything that was said."""
    done = subprocess.run([sys.executable, "-B", ROOT / "scripts/core_theorem.py", "--json", "--jobs", "1", "--search", str(search), *map(str, args)], text=True, capture_output=True)
    try:
        found = json.loads(done.stdout)
    except ValueError:
        found = None
    return done.returncode, found, done.stdout + done.stderr


def write(root, files):
    for name, text in files.items():
        (root / name).parent.mkdir(parents=True, exist_ok=True)
        (root / name).write_text(text)
    return root


def taking_as(label, name):
    """The line that imports the contract `name` from the file `label`, under the name of this file."""
    return f'hence_import {name}{f" as {label}" if name != label else ""} from "../{label}.hence"\n'


SILENT = """import Hence.Theory
open Hence.Core Spec
hence_import Count from "../Count.hence"
def small (h : Life Count.spec) : Prop := h.now.n ≤ 5
theorem kept (h : Life Count.spec) (_ : 0 < h.calls.length) : small h := h.valid
theorem gained (h : Life Count.spec) (G : Group) : h.gain G 0 = h.gain G 0 := rfl
"""
IMPOSSIBLE = """import Hence.Theory
open Hence.Core Spec
hence_import Count from "../Count.hence"
theorem impossible (h : Life Count.spec) (big : 5 < h.now.n) : h.now.n = 7 := absurd h.valid (Nat.not_le.mpr big)
"""


def silent(root):
    """ "proved" needs an answer of each check. Without one the report names the check, and nobody can accept that."""
    write(root, {"Count.hence": "contract Count {\n  state n: UInt\n  invariant n <= 5\n  external put(m: UInt) {\n    require m <= 5\n    n = m\n  }\n}\n",
                 "theorems/Silent.lean": SILENT})
    audits, audited, search = {}, core_theorem.audited, core_theorem.search

    def once(folders, *args):
        """The answers of the audit stay the same, so each case takes only what it changes."""
        key = args if "HenceSure_All" in args else "theorems"
        if key not in audits:
            audits[key] = audited(folders, *args)
        rows, read_, why = json.loads(json.dumps(audits[key]))
        return rows, read_, why

    def said(folder, *more):
        out = io.StringIO()
        before = core.deadline, core.core_stop.late, core_theorem.minutes
        with redirect_stdout(out), redirect_stderr(io.StringIO()):
            code = core_theorem.main(["--json", "--jobs", "1", "--search", "2", *more, str(folder)])
        need(before == (core.deadline, core.core_stop.late, core_theorem.minutes), "the deadline escaped the command")
        return code, {r["name"]: r for r in json.loads(out.getvalue())["theorems"]}

    def not_proved(what, change, missing=None, names=("kept", "gained"), *more):
        """Runs the report with this change, which has to take "proved" from these theorems."""
        def changed(folders, *args):
            rows, read_, why = once(folders, *args)
            if "HenceSure_All" not in args:
                change(rows, read_)
            return rows, read_, why
        core_theorem.audited = changed
        try:
            code, rows = said(root, *more)
        finally:
            core_theorem.audited = once
        need(code not in (0, 1) and all(rows[n]["status"] != "proved" for n in names), f"{what}: {code}, {rows}")
        need(missing is None or all(any(missing in c["says"] for c in rows[n]["conditions"]) for n in names), f"{what}, and what is said: {rows}")
        return rows
    core_theorem.audited = once
    checks, each = list(core_theorem.CHECKS), list(core_theorem.EACH)
    try:
        code, rows = said(root)
        need(code == 0 and {n: r["status"] for n, r in rows.items()} == {"kept": "proved", "gained": "proved"}, f"with all answers: {code}, {rows}")

        def fails(*_):
            raise KeyError("no answer")
        for table, name in ((core_theorem.CHECKS, "kept checks"), (core_theorem.EACH, "checks of a source")):
            for i, row in enumerate(list(table)):
                title = row[0].format("Count")
                for answer in (lambda *_: None, lambda *_: [], lambda *_: True, lambda *_: ["a text"], fails):
                    table[i] = (*row[:-1], answer)
                    whose = ("gained",) if row[-1] is core_theorem.its_gains else ("kept", "gained")
                    # Only a theorem about several contracts needs this one.
                    several = row[-1] is core_theorem.nobody_meanwhile
                    not_proved(f"{name}, {title}", lambda rows, read_: [r.update(together=True) for r in rows if several], f"{core_theorem.NOT_SHOWN}: {title}", whose)
                table[i] = row
        # Nobody can take what no check has said.
        core_theorem.CHECKS[0] = (*checks[0][:-1], lambda x: None)
        not_proved("--accept", lambda rows, read_: None, None, ("kept", "gained"), "--accept", "kept", "--accept", "gained")
        core_theorem.CHECKS[0] = checks[0]
        # An answer that is missing is no empty answer. These fields decide, and the others only describe.
        for field in "open", "refuted", "axioms", "rests", "same", "specs", "full", "words", "uses", "foreign", "contract", "handmade", "strings", "unclear", "granted", "met", "gaps", "spoken", "gains", "named", "about", "others", "own", "mirrored", "together":
            # A theorem without a gain needs no answer about gains, and one that names its source needs none about the others.
            not_proved(f"no answer for {field}", lambda rows, read_: [r.pop(field) for r in rows], None, ("gained",))
        for field in "compared", "text", "sha", "asks", "version", "assumes":
            not_proved(f"no answer about the source for {field}", lambda rows, read_: [y.pop(field) for r in rows for y in r["read"].values()])
        not_proved("a source that is not there", lambda rows, read_: [r.update(read={}) for r in rows])
        # An audit that has not seen a theorem, and a file that does not say where its theorems stand.
        rows = not_proved("no row", lambda rows, read_: rows.clear())
        need("was not found" in rows["kept"]["errors"][0]["message"], f"a theorem without a row: {rows}")
        placed = core_theorem.placed
        core_theorem.placed = lambda project: []
        try:
            not_proved("no place", lambda rows, read_: None)
        finally:
            core_theorem.placed = placed
        # What a condition is made of. Without a part of it the condition stays, or the report says that the check gave no answer.
        gap = write(root / "gap", {"Look.hence": (ROOT / "tests/core/theorems/words/Look.hence").read_text(), "theorems/Look.lean": "import Hence.Theory\nopen Hence.Core Spec\n"
                    "hence_import Look from \"../Look.hence\"\ntheorem looks (h : Life Look.spec) (G : Group) : h.gain G h.now.coin = h.gain G h.now.coin := rfl\n"})
        audits.clear()
        code, whole = said(gap)
        whole = [c for c in whole["looks"]["conditions"] if c["about"] == "gain"]
        need(code == 4 and whole, f"a transfer that is a view: {whole}")
        for field in next(r["gaps"][0] for r in audits["theorems"][0] if r["name"] == "looks"):
            def less(folders, *args):
                rows, read_, why = once(folders, *args)
                for x in (x for r in rows for x in r["gaps"]) if "HenceSure_All" not in args else ():
                    del x[field]
                return rows, read_, why
            core_theorem.audited = less
            code, rows = said(gap)
            left = [c for c in rows["looks"]["conditions"] if c["about"] in ("gain", "check")]
            need(code == 4 and (left == whole or any(c["says"].startswith(core_theorem.NOT_SHOWN) for c in left)), f"a condition without {field}: {code}, {rows}")
        core_theorem.audited = once
        # The search can say what it wants. An example counts if Lean has accepted it.
        write(root / "forged", {"Count.hence": (root / "Count.hence").read_text(), "theorems/Impossible.lean": IMPOSSIBLE})
        audits.clear()
        core_theorem.search = lambda project, *_: ([], {("theorems.Impossible", "impossible"): {"theorem": "impossible", "met": True, "text": "creates Count()", "contract": "Count"}})
        code, rows = said(root / "forged")
        need(code == 4 and [c["about"] for c in rows["impossible"]["conditions"]] == ["history"] and "met" not in rows["impossible"]["premises"], f"an example that nobody has checked: {rows}")
    finally:
        core_theorem.audited, core_theorem.search = audited, search
        core_theorem.CHECKS[:], core_theorem.EACH[:] = checks, each
    print("not proved: every theorem for which one check has no answer")


def disguised(root):
    """Words that mean something else than they seem to. The report names each of them, whatever its own name is, and prints a statement whole."""
    folder, deep = ROOT / "tests/core/theorems/disguised", 80
    write(root, {f"theorems/{x.relative_to(folder)}": x.read_bytes().decode() for x in folder.rglob("*.*")} | {"words/Pair.hence": (folder.parent / "words/Pair.hence").read_text(),
        "theorems/Deep.lean": "import Hence.Theory\nopen Hence.Core Spec\nhence_import Count from \"Count.hence\"\ntheorem deep (h : Life Count.spec) : "
        + "".join(f"(h.now.n = {i} ∨ " for i in range(1000, 1000 + deep)) + "h.me = h.me" + ")" * deep + " := by repeat (first | exact rfl | apply Or.inr)\n",
        "theorems/Own.lean": "import Hence.Theory\nopen Hence.Core Spec\nhence_import Count from \"Count.hence\"\n"
        # It is printed like the life of the engine.
        "abbrev Count.spec.Life : Prop := True\ntheorem own : Count.spec.Life := trivial\ntheorem real (h : Life Count.spec) : h.me = h.me := rfl\n"
        # This one is honest, and the report cannot know it.
        "structure Two where\n  p : Hence.Core.Spec\ndef two : Two := ⟨Count.spec⟩\ntheorem field (h : Life two.p) : h.me = h.me := rfl\n"})
    code, found, said = run(root, search=0)
    need(found and not found["errors"], f"disguises: {code}, {said}")
    rows = {(Path(r["file"]).stem, r["name"]): r for r in found["theorems"]}
    named = {k: [u["name"] for u in r["uses"]] for k, r in rows.items()}
    need(named["Underscore", "forged"] == ["_le"] and named["Private", "forged"] == ["mine"] and "zero" in named["OwnZero", "forged"], f"the words of a file: {named}")
    need(all(named[k] for k in rows if k[0] == "Named"), f"every instance is named: {named}")
    gain = {k: [c["says"] for c in r["conditions"] if c["about"] == "gain"] for k, r in rows.items()}
    need(gain["OwnZero", "forged"] and all(any("coin.transfer" in x for x in gain[k]) for k in (("OwnZero", "fixed"), ("OwnZero", "forged"), ("Spelled", "normal"))), f"a token that looks like ether: {gain}")
    need(all(gain["Spelled", x] and not any("names no source" in y for y in gain["Spelled", x]) for x in ("unfolded", "alone", "summed", "law", "through")), f"other forms of a gain: {gain}")
    text = " ".join(rows["Deep", "deep"]["statement"].split())
    need("⋯" not in text and all(f"h.now.n = {i} ∨" in text for i in range(1000, 1000 + deep)), f"a long statement: {text}")
    [life] = rows["Own", "own"]["uses"]
    need(life["like"] == "Hence.Core.Spec.Life" and "Count.spec.Life, a definition of this project and not Hence.Core.Spec.Life, " in "\n".join(core_theorem.show([rows["Own", "own"]], [])), f"a life that is none: {life}")
    real = rows["Own", "real"]
    need(real["statement"].startswith("∀ (h : Count.spec.Life)") and "Life Count.spec)" in real["full"], f"a life that is printed like another word: {real}")
    # Two contracts of one name. The theorem is false for the other one.
    human = "\n".join(core_theorem.show(found["theorems"], found["errors"], found["contracts"]))
    files = {k: [Path(x["file"]).parts[-2:] for x in r["sources"]] for k, r in rows.items() if k[0] in ("Older", "Inline")}
    need(files["Older", "small"] == [("older", "Count.hence")] and files["Inline", "letLe"] == [("theorems", "Count.hence")], f"the file of a source: {files}")
    need(re.search(r"^  speaks about Count, \S*theorems/older/Count\.hence$", human, re.M), f"the old copy in the report: {human}")
    # What a terminal would obey. The command reads a carriage return as a line break, and Lean compiles that text. A name cannot make a row, and a comment cannot look like a line of the report.
    need(all(unicodedata.category(x) not in ("Cc", "Cf") for x in human if x != "\n"), f"signs for the terminal: {human!r}")
    need(not re.search(r"^safe: proved", human, re.M) and "q\\u{1b}[2K\\u{a}hidden" in human and "  | fine \\u{1b}[2K" in human and "a\\u{202e}" in human, f"names with signs: {human}")
    need("\x1b" not in said and "\u202e" not in said and any("\x1b" in r["name"] for r in found["theorems"]), "the same names in JSON")
    # What Lean does not print. The full form is the statement, and it stands in the report.
    full = {name: rows["Inline", name]["full"] for name in ("letLe", "atLe", "atPlus", "minus", "chosen", "inFin")}
    parts = {"letLe": "=> True", "atLe": "=> True", "atPlus": "HAdd.mk", "minus": "Nat.sub", "chosen": "Classical.choose", "inFin": "Fin "}
    need(all(full[n] and part in full[n] for n, part in parts.items()), f"what is not printed: {full}")
    need(": Fin 6)" in rows["Inline", "inFin"]["statement"], f"the type of a number: {rows['Inline', 'inFin']}")
    need(all(rows[k]["full"] for k in rows if k[0] in ("Named", "Private", "Underscore")), f"an instance of the file: {rows}")
    need(all(not rows[k]["full"] for k in (("Spelled", "normal"), ("Deep", "deep"), ("Macro", "fine"))), f"an honest statement: {rows}")
    need(not any(c["about"] == "text" for r in rows.values() for c in r["conditions"]), f"each statement comes back in one of its forms: {rows}")
    [limit] = rows["Behind", "small"]["uses"]
    need(limit["name"] == "limit" and "q" in limit["says"], f"a theorem behind a word: {limit}")
    need(code == 3 and rows["Macro", "made"]["status"] == "open" and rows["Macro", "made"]["line"] == 7, f"a theorem that a macro has made: {code}, {rows['Macro', 'made']}")
    # A specification without a source, however it is picked. The statement beside it can speak about a real source.
    need(all(rows["Spec", x]["status"] == "error" and any(part in e["message"] for e in rows["Spec", x]["errors"])
             for x, part in {"written": "no source stands behind it"}.items() | dict.fromkeys(("chosen", "byChoice", "byEpsilon", "alone"), "cannot say which source").items()), f"a specification without a source: {[r for k, r in rows.items() if k[0] == 'Spec']}")
    need([e["message"] for e in rows["Own", "field"]["errors"]] == [e["message"] for e in rows["Spec", "chosen"]["errors"]], f"the field of a structure: {rows['Own', 'field']}")
    # What the report shows already.
    need(all(named["Visible", x] for x in ("letter", "sign")) and all(gain["Visible", x] for x in ("boundEther", "inFun")), f"what a reader can see: {named}, {gain}")
    print("named: every word that is not the one of the engine")


def reading():
    """The small reader of Lean's text finds imports and theorems where Lean finds them."""
    need(core_theorem.imports(FIRST) == ["Hence.Theory", "lemmas.Words"], "imports of a file with comments")
    need(core_theorem.imports("module\npublic import A.B\nimport all C -- import D\n/- import E -/\nimport «F»\ndef x := 1\nimport G") == ["A.B", "C", "F"], "all forms of an import")
    text = "/-- a\nb -/\n@[simp, foo [x]]\nprivate theorem t : 1 = 1 := rfl\nhence_import X\nopen A in theorem u : 2 = 2 := rfl\n"
    need([core_theorem.written(text, *at) for at in ((1, 0), (4, 0), (5, 0), (6, 10))] == ["theorem", "theorem", "part", "theorem"], "a theorem behind comments and attributes")
    text = "import A\nnamespace B.C\n/-- theorem no : -/\n@[simp, foo]\nprivate theorem t (x : Nat) : 1 = 1 := rfl\nsection\nlemma u: 2=2 := rfl\nend\nend B.C\n/- theorem\n theorem z -/\ntheorem v{n} : 1=1\nopen A in theorem w : 1=1 := rfl\nset_option a 1 in\ntheorem x : 1=1 := rfl"
    need(core_theorem.declared(text) == [("B.C.t", 5), ("B.C.u", 7), ("v", 12), ("w", 13), ("x", 15)], f"the theorems of a text: {core_theorem.declared(text)}")


def honest(root):
    write(root, {"lemmas/Words.lean": WORDS, "theorems/First.lean": FIRST})
    shutil.copy(ROOT / "examples/auto/Count.hence", root)
    code, found, said = run(root)
    need(code == 3 and found and found["status"] == "false", f"a project with false and open theorems: {code}, {said}")
    rows = {r["name"]: r for r in found["theorems"]}
    need({n: r["status"] for n, r in rows.items()} == {"fits_a_word": "proved", "has_an_address": "proved", "unfinished": "false", "uses_a_guess": "false",
                                                       "unproved": "open", "wrong": "false", "about_no_call": "conditional", "not_about_a_life": "conditional", "about_nothing": "proved"}, f"the status of each theorem: {said}")
    broken = rows["unfinished"]["counterexample"]
    need([c["method"] for c in broken["calls"]] == ["constructor", "increase"] and broken["sides"][1] == "5" and "Alice calls increase" in broken["text"], f"a counterexample: {broken}")
    need(rows["about_no_call"]["premises"] == {"met": False} and rows["about_no_call"]["conditions"] == [{"about": "history", "says": core_theorem.NOT_MET}] and rows["fits_a_word"]["premises"]["met"] is True and "calls" in rows["fits_a_word"]["premises"]["text"]
         and "histories of one contract" in rows["about_nothing"]["premises"]["why"], f"whether the premises can be met: {[r.get('premises') for r in rows.values()]}")
    need(rows["unproved"]["search"]["attempts"] > 0, f"the search that finds nothing: {rows['unproved']}")
    need(rows["fits_a_word"]["statement"] == "∀ (h : Count.spec.Life), h.now.total < 2 ^ 256", f"a statement: {rows['fits_a_word']['statement']}")
    good = rows["has_an_address"]
    need(good["doc"] == "The contract has an address." and "Count.spec.Life" in good["statement"] and len(good["native"]) == 1, f"a proved theorem: {good}")
    need([x["spec"] for x in good["about"]] == ["Count.spec"] and rows["about_nothing"]["about"] == [], "what the theorems are about")
    need([x["name"] for x in rows["uses_a_guess"]["waits"]] == ["guess"], "the open lemma behind a theorem")
    need(len(rows["wrong"]["errors"]) == 1 and "omega" in rows["wrong"]["errors"][0]["message"], "the message of a failed proof")
    need(found["errors"] == [], f"errors without a theorem: {found['errors']}")
    # Nothing has changed, so Lean compiles nothing. Then the source changes, and what it says as well.
    before = {p: p.stat().st_mtime_ns for p in (core_theorem.kept(root) / "lean").rglob("*.olean")}
    need(run(root)[:2] == (code, found), "the second run says something else")
    need(before == {p: p.stat().st_mtime_ns for p in before}, "the second run compiles again")
    text = (root / "Count.hence").read_text()
    (root / "Count.hence").write_text(text.replace("n: UInt", "m: UInt").replace("+= n", "+= m"))
    changed = {r["name"]: r for r in run(root)[1]["theorems"]}["has_an_address"]["about"]
    need(changed != good["about"], "another source with an old compiled file")
    (root / "Count.hence").write_text(text)


def complete(root):
    """Files without a fault: exit code 0, one file alone, and several at the same time."""
    write(root, {"lemmas/Words.lean": WORDS.split("theorem guess")[0], "theorems/One.lean": FIRST.split("/-- Four calls")[0],
                 "theorems/deep/Two.lean": "import theorems.One\ntheorem two : 2 = 2 := rfl\n"})
    shutil.copy(ROOT / "examples/auto/Count.hence", root)
    code, found, said = run(root, "--accept", "about_no_call")
    need(code == 0 and found["status"] == "accepted" and len(found["theorems"]) == 4, f"a finished project: {code}, {said}")
    code, found, said = run(root / "theorems/deep/Two.lean")
    need(code == 0 and [r["name"] for r in found["theorems"]] == ["two"], f"one file of a project: {code}, {said}")


def library(root):
    """The library in a Lean project of somebody else, without this command, a package or a solver."""
    write(root, {"lakefile.toml": f'name = "mine"\ndefaultTargets = ["Mine"]\n[[require]]\nname = "hence"\npath = {json.dumps(str(ROOT))}\n[[lean_lib]]\nname = "Mine"\n',
                 "lean-toolchain": (ROOT / "lean-toolchain").read_text(), "Pool.hence": (ROOT / "tests/core/theorems/ProductPool.hence").read_text(),
                 "RoundedUp.hence": (ROOT / "tests/core/theorems/ProductPoolRoundedUp.hence").read_text(),
                 "Mine.lean": 'import Hence.Theory\nopen Hence.Core\nhence_import ProductPool as Pool from "Pool.hence"\nhence_import ProductPoolRoundedUp as RoundedUp from "RoundedUp.hence"\n'
                              "theorem no_arbitrage : NoArbitrage Pool first second := by auto_hence\n"
                              "set_option hence.refute.jobs 1\nset_option hence.refute.seconds 60\nrefute rounding_pays : NoArbitrage RoundedUp first second\n"
                              "example : ¬ NoArbitrage RoundedUp first second := rounding_pays\n"})
    env = {k: v for k, v in os.environ.items() if k not in ("HENCE_SOLVER_PYTHON", "LEAN_PATH")}
    done = subprocess.run(["lake", "build"], cwd=root, env=env, text=True, capture_output=True)
    said = done.stdout + done.stderr
    need(done.returncode == 0 and " calls back(" in said, f"a Lean project that requires the library: {said}")
    need("warning" not in said, f"warnings from the library: {said}")


BIRTH = """contract {} {{
  state n: UInt
  invariant n <= 2^200
  constructor(a: UInt, b: UInt) {{
    require a <= 2^64 && b <= 2^64 && {}
    n = a + b
  }}
  external more() {{ if n < 2^64 {{ n += 1 }} }}
}}
"""
# What the constructor demands, and what a theorem about the contract is then.
BORN = {"Nobody": ("a < b && b < a", "error"), "Particular": ("a == 1234567 && b == a * a + 3", "proved"),
        # The product of the primes 1234567890123456817 and 3141592653589793239. The search does not find them, and nothing shows that there are none.
        "Primes": ("1 < a && a < b && a * b == 3878509413969702993931275206975060263", "conditional")}


def empty(root):
    """Before a theorem counts, there is a history that it speaks about. If it is shown that there is none, the theorem is an error. If
    nobody has found one, it counts only once somebody accepts that."""
    write(root, {"theorems/Empty.lean": 'import Hence.Theory\nopen Hence.Core Spec\nhence_import Count from "../Count.hence"\n'
        "theorem never (h : Life Count.spec) (low : h.now.total < 3) (high : 5 < h.now.total) : h.now.total = 100 := by omega\n"
        "theorem hidden (h : Life Count.spec) (none : ∀ c ∈ h.calls, c.ctx.self ≠ h.me) (some : h.calls ≠ []) : h.now.total = 100 := by\n"
        "  obtain ⟨c,cs,e⟩ := List.exists_cons_of_ne_nil some\n"
        "  have run := h.run; rw [e] at run; cases run with | cons fits _ => exact absurd fits.self (none c (by simp [e]))\n"
        "theorem unknown (h : Life Count.spec) (f : Nat → Nat) (odd : ∀ n, f n = n + 1) : f h.now.total = h.now.total + 1 := odd _\n"
        "theorem real (h : Life Count.spec) (low : 3 < h.now.total) : 2 < h.now.total := by omega\n"
        "theorem no_contract : 1 + 1 = 2 := rfl\n"
        # A claim can be written as a premise that never holds.
        "theorem negated (h : Life Count.spec) : ∀ c ∈ h.calls, c.method = \"increase\" → c.method = \"count\" → False := by intro c _ a b; simp [a] at b\n"
        "theorem primes (h : Life Count.spec) (a b : Nat) (_ : 1 < a) (_ : a < b) (_ : a * b = 1000000016000000063) : h.me = h.me := rfl\n"
        + "".join(f'hence_import {x} from "../{x}.hence"\ntheorem of{x} (h : Life {x}.spec) : h.me = h.me := rfl\n' for x in BORN)} | {f"{x}.hence": BIRTH.format(x, test) for x, (test, _) in BORN.items()})
    shutil.copy(ROOT / "examples/auto/Count.hence", root)
    code, found, said = run(root, search=5)
    rows = {r["name"]: r for r in found["theorems"]}
    human = "\n".join(core_theorem.show(found["theorems"], [], found["contracts"]))
    need(code == 3 and found["status"] == "error", f"proved theorems about nothing: {said}")
    need({n: r["status"] for n, r in rows.items()} == {"never": "error", "hidden": "error", "primes": "conditional", "unknown": "conditional", "negated": "proved", "real": "proved", "no_contract": "proved"}
         | {f"of{x}": status for x, (_, status) in BORN.items()}, f"which count: { {n: r['status'] for n, r in rows.items()} }")
    need(rows["never"]["empty"] == "no history meets its premises, so it says nothing" and "never: no history meets its premises, so it says nothing, " in human, f"premises that contradict each other: {human}")
    need(rows["ofNobody"]["empty"] == "nobody can create Nobody, so it says nothing" and "ofNobody: nobody can create Nobody, so it says nothing, " in human, f"a constructor that always fails: {human}")
    need(rows["ofPrimes"]["conditions"] == [{"about": "history", "says": core_theorem.NOT_CREATED.format("Primes")}], f"a constructor that nobody could satisfy: {rows['ofPrimes']}")
    need("creates Particular(" in rows["ofParticular"]["premises"]["text"], f"a constructor that needs particular arguments: {rows['ofParticular']}")
    need([x for x in ("Count", "Particular", "Nobody", "Primes") if f"{x}: the engine has shown" in human] == ["Count", "Particular"], f"what is said about histories that nobody has seen: {human}")
    need(rows["primes"]["conditions"] == [{"about": "history", "says": core_theorem.NOT_MET}], f"premises that nobody could meet: {rows['primes']}")
    need(rows["unknown"]["conditions"][0]["says"].startswith(core_theorem.NOT_KNOWN), f"premises that the search does not understand: {rows['unknown']}")
    need(rows["real"]["premises"]["met"] and "calls increase" in rows["real"]["premises"]["text"] and not rows["real"]["conditions"], f"premises that hold: {rows['real']}")
    lines, empty_ = human.splitlines(), ["ofPrimes", "primes", "unknown"]
    need(all(("proved only under the conditions below" in x) == (x.partition(":")[0] in empty_) for x in lines if ": proved" in x), f"the first lines: {human}")
    need(sorted(lines[i - 1].partition(":")[0] for i, x in enumerate(lines) if x.startswith("  ONLY IF ")) == empty_, f"the conditions stand below the names: {human}")
    # Whoever has a reason can take a condition, one theorem at a time, and the report says so. That a theorem says nothing is no condition.
    code, found, said = run(root, "--accept", "never", "--accept", "primes")
    need(code == 3 and [r["name"] for r in found["theorems"] if r["accepted"]] == ["primes"], f"one that says nothing: {said}")
    whole = (root / "theorems/Empty.lean").read_text()
    write(root, {"theorems/Empty.lean": whole.replace(whole[whole.index("theorem never"):whole.index("theorem unknown")], "").replace("theorem ofNobody (h : Life Nobody.spec) : h.me = h.me := rfl\n", "")})
    code, found, said = run(root, "--accept", "unknown", "--accept", "primes")
    need(code == 4 and [r["name"] for r in found["theorems"] if r["accepted"]] == ["unknown", "primes"], f"two of three: {said}")
    code, found, said = run(root, *(y for x in empty_ for y in ("--accept", x)))
    human = "\n".join(core_theorem.show(found["theorems"], []))
    need(code == 0 and found["status"] == "accepted" and human.count("  ACCEPTED ") == human.count("proved only under the conditions below, which --accept takes") == 3, f"all of them: {human}")
    code, _, said = run(root, "--accept", "nobody")
    need(code == 1 and "there is no theorem of this name" in said, f"a name that no theorem has: {said}")
    code, found, said = run(root, search=0)
    need(code == 4 and all(r["conditions"] for r in found["theorems"] if r["about"]), f"without a search nobody knows: {said}")


def unclear(root):
    """A statement with an error is not searched, and the report shows the names that a statement can use."""
    write(root, {"theorems/Wrong.lean": 'import Hence.Theory\nopen Hence.Core Spec\nhence_import Count from "../Count.hence"\n'
                                        "theorem amount (h : Life Count.spec) : h.now.amount < 5 := by sorry\n"
                                        "theorem from_nobody (h : Life Count.spec) : ∀ c ∈ h.calls, c.from ≠ 0 := by sorry\n"
                                        "theorem no_method (h : Life Count.spec) (none : ∀ c ∈ h.calls, c.method ≠ \"raise\") : h.calls = h.calls := rfl\n"
                                        "theorem a_field (h : Life Count.spec) (some : ∃ c ∈ h.calls, c.method = \"increase\") : h.state \"total\" [] = h.now.total := rfl\n"})
    shutil.copy(ROOT / "examples/auto/Count.hence", root)
    code, found, said = run(root)
    row = found["theorems"][0]
    need(code == 3 and found["status"] == row["status"] == "error" and row["search"] == {"why": "its statement has an error"}, f"a statement with an error: {said}")
    # An import that has failed is tried again once its files are repaired, also if the file with the theorem is the same.
    whole = (root / "Count.hence").read_text()
    for broken in (None, whole.replace("total += n", "total += m"), 'import "Missing.hence"\n' + whole):
        (root / "Count.hence").unlink() if broken is None else (root / "Count.hence").write_text(broken)
        code, bad, said = run(root)
        need(code == 3 and "Count.hence" in bad["errors"][0]["message"], f"an import that fails: {code}, {said}")
    (root / "Count.hence").write_text(whole)
    code, again, said = run(root)
    need(again == found, f"the repaired import: {said}")
    need([x["line"] for x in row["errors"]] == [4] and row["errors"][0]["message"].endswith("Count.State has these fields: total"), f"the names of the state: {row['errors']}")
    caller, wrong, right = found["theorems"][1:]
    need(caller["status"] == "error" and "Call has these fields: caller, paid, time, method," in caller["errors"][0]["message"], f"the names of a call: {caller['errors']}")
    need(wrong["status"] == "conditional" and wrong["conditions"] == [{"about": "names", "says": 'the statement means what it says. It names "raise", and no contract here has a method, field, '
                                                                       "event or error of this name. Count has the methods count, increase"}] and right["status"] == "proved", f"a method that does not exist: {found}")
    human = "\n".join(core_theorem.show(found["theorems"], []))
    # A truth value of the source is compared with `true`.
    write(root, {"Door.hence": "contract Door {\n  state open: bool\n  state pushed: uint256\n  relation knows(address): bool\n  external push() { open = true }\n  external shut() { open = false }\n}\n",
                 "theorems/Wrong.lean": 'import Hence.Theory\nopen Hence.Core Spec\nhence_import Door from "../Door.hence"\n'
                                        "theorem one (h : Life Door.spec) (yes : h.now.open = true) : h.now.open ≠ false := by omega\n"
                                        "theorem never (h : Life Door.spec) : h.now.open = false := by sorry\n"
                                        # 1 and 0 would be amounts and addresses here.
                                        "theorem an_amount (h : Life Door.spec) (all : h.now.pushed = true) : h.now.pushed = 1 := all\n"
                                        "theorem an_address (h : Life Door.spec) : h.now.knows true = h.now.knows true := rfl\n"
                                        "theorem a_caller (h : Life Door.spec) : ∀ c ∈ h.calls, c.caller ≥ false := by simp\n"})
    code, found, said = run(root)
    need([r["status"] for r in found["theorems"]] == ["proved", "false", "error", "error", "error"] and found["theorems"][0]["premises"]["met"], f"a truth value: {said}")
    need([r["errors"][0]["message"] for r in found["theorems"][2:]] == ["h.now.pushed is a uint256, so it cannot be compared with true", "knows has an address as its key, so it cannot be true",
                                                                         "c.caller is a number, so it cannot be compared with false"], f"what is wrong with them: {said}")
    need("no_method: proved only under the conditions below, " in human and "a_field: proved, " + right["file"] in human, f"the first line does not hide a condition: {human}")
    # A definition of the user can say anything, so the report names it. It has no name of the engine.
    write(root, {"theorems/Wrong.lean": "/-- Says nothing. -/\ndef Hence.NoInflation (n : Nat) : Prop := n = n\ndef fits (n : Nat) : Prop := n < 5\n"
                                        "theorem lookalike : Hence.NoInflation 3 := rfl\ntheorem mine : fits 3 := by unfold fits; decide\n"})
    code, found, said = run(root)
    rows = {r["name"]: r for r in found["theorems"]}
    need(rows["lookalike"]["status"] == "error" and "Names in Hence belong to the engine" in rows["lookalike"]["errors"][0]["message"], f"a name of the engine: {said}")
    need(rows["mine"]["status"] == "proved" and [(x["name"], x["line"]) for x in rows["mine"]["uses"]] == [("fits", 3)], f"a definition of the user: {said}")


def joined(root):
    """A counterexample names the file and the line, also if the source imports another one."""
    write(root, {"Twice.hence": 'import "parts/Count.hence"\n\ncontract Twice {\n  state total: uint256\n\n  external add(n: uint256) { total += n }\n}\n',
                 "parts/Count.hence": (ROOT / "examples/auto/Count.hence").read_text(),
                 "theorems/Small.lean": 'import Hence.Theory\nopen Hence.Core Spec\nhence_import Twice from "../Twice.hence"\n'
                                        "theorem small (h : Life Twice.spec) : h.now.total < 7 := by sorry\n"})
    code, found, said = run(root, search=20)
    text = found["theorems"][0]["counterexample"]["text"]
    need(code == 3 and "Alice calls add(n = 7)  (../Twice.hence, line 6)" in text, f"the line of a call: {said}")


def apart(root):
    """Files that do not import each other can use one name for two things. Lean does not hold two private names that look the same."""
    count = (ROOT / "examples/auto/Count.hence").read_text()
    # The last proof needs a private theorem of the engine, which keeps its name although both files have a private one that begins with Hence too.
    lemma = ("import Hence.Core.Theory.Project\nimport Hence.Core.Tactic.Distinct\nprivate def step (n : Nat) : Nat := n + {0}\nprivate theorem helper : step 1 = 1 + {0} := by native_decide\n"
             "private theorem Hence.own (n : Nat) : (10^18 * (n+1) = 0) = False := by simp only [Hence.Core.Tactic.distinct]\n"
             "theorem use{0} : {0} < 9 := by have := helper; have := Hence.own 1; decide\n")
    file = ('import Hence.Theory\nopen Hence.Core Spec\nhence_import Count as Token from "../{0}.hence"\nprivate theorem helper (h : Life Token.spec) : h.me < 2^160 := h.born.self ▸ h.born.real.self\n'
            "theorem address (h : Life Token.spec) : h.me < 2^160 := helper h\ntheorem small (h : Life Token.spec) : h.now.total < {1} := by {2}\n")
    word = "have := h.valid; simp_all [Token.Valid]"
    write(root, {"Count.hence": count, "Other.hence": count.replace("increase", "raise"), "lemmas/One.lean": lemma.format(1), "lemmas/Two.lean": lemma.format(2),
                 "theorems/First.lean": file.format("Count", 5, "sorry"), "theorems/Second.lean": file.format("Other", 7, "sorry"), "theorems/Third.lean": file.format("Count", "2^256", word),
                 "theorems/Both.lean": "import lemmas.One\nimport lemmas.Two\ntheorem both : 1 < 9 ∧ 2 < 9 := ⟨use1,use2⟩\n"})
    code, found, said = run(root, search=20)
    need(code == 3 and found, f"files that use the same names: {code}, {said}")
    rows = {(Path(r["file"]).stem, r["name"]): r for r in found["theorems"]}
    need({at: r["status"] for at, r in rows.items()} == {("Both", "both"): "proved"} | {(x, n): "proved" for x in ("First", "Second", "Third") for n in ("helper", "address")}
         | {("First", "small"): "false", ("Second", "small"): "false", ("Third", "small"): "proved"}, f"the status of theorems with one name: {said}")
    for x, method in ("First", "increase"), ("Second", "raise"):
        need(rows[x, "small"]["counterexample"]["calls"][-1]["method"] == method, f"the history of {x}: {rows[x, 'small']}")
    need(len(rows["Both", "both"]["native"]) == 2, f"two private results of compiled code: {rows['Both', 'both']}")
    texts = {x: rows[x, "small"]["about"][0]["sourceSha256"] for x in ("First", "Second", "Third")}
    need(texts["First"] == texts["Third"] != texts["Second"], f"the text behind each: {texts}")


def ready(root):
    """A ready property in one line is proved, broken by a history, or open with a proposal. The report says what it means and
    what it takes for granted."""
    pools = {"Pool": ("ProductPool", "proved"), "RoundedUp": ("ProductPoolRoundedUp", "false"), "Bare": ("ProductPoolBare", "open")}
    write(root, {f"{x}.hence": (ROOT / f"tests/core/theorems/{file}.hence").read_text() for x, (file, _) in pools.items()} | {
        "theorems/Protocol.lean": "import Hence.Theory\nopen Hence.Core\n" + "".join(taking_as(x, name) for x, (name, _) in pools.items())
                                  + "".join(f"theorem about{x} : NoArbitrage {x} first second := by auto_hence\n" for x in pools)})
    code, found, said = run(root, search=30)
    rows = {r["name"].removeprefix("about"): r for r in found["theorems"]}
    need(code == 3 and {x: r["status"] for x, r in rows.items()} == {x: status for x, (_, status) in pools.items()}, f"three pools: {said}")
    for x, r in rows.items():
        need(r["statement"] == f"NoArbitrage {x} first second" and r["ready"]["name"] == "NoArbitrage" and "has won none of them" in r["ready"]["says"], f"what a ready property says: {r}")
        need(len(r["granted"]) == 2 and any("tokens are honest" in x and "Nobody has code at the address 0" in x for x in r["granted"]) and LIFE in r["granted"], f"what a ready property takes for granted: {r}")
    need("invariant first != second" in rows["Bare"]["errors"][0]["message"], f"a proposal: {rows['Bare']}")
    need(any(c["method"] == "back" for c in rows["RoundedUp"]["counterexample"]["calls"]), f"the trade that breaks it: {rows['RoundedUp']}")
    human = "\n".join(core_theorem.show(found["theorems"], []))
    # The vault has to be the token's or that of ether, and the report shows both as they were written.
    vaults = {"Token": ("TokenVault", "asset"), "Ether": ("EtherVault", "ether")}
    write(root / "vaults", {f"{x}.hence": (ROOT / f"tests/core/theorems/{file}.hence").read_text().replace("../../../examples/core/", "") for x, (file, _) in vaults.items()} | {
        "tokens/ERC20.hence": (ROOT / "examples/core/tokens/ERC20.hence").read_text(),
        "theorems/Vaults.lean": "import Hence.Theory\nopen Hence.Core\n" + "".join(taking_as(x, name) for x, (name, _) in vaults.items())
                                + "".join(f"theorem about{x} : NoInflation {x} {asset} deposit (10^6) := by auto_hence\n" for x, (_, asset) in vaults.items())})
    code, of_vaults, said = run(root / "vaults")
    need(code == 0 and {r["statement"] for r in of_vaults["theorems"]} == {f"NoInflation {x} {asset} deposit (10 ^ 6)" for x, (_, asset) in vaults.items()}, f"two vaults: {said}")
    # The trades that were found stay, whatever the next search is told.
    code, short, said = run(root, search=1)
    of = lambda found: next(r["counterexample"]["text"] for r in found["theorems"] if r["name"] == "aboutRoundedUp")
    need({r["name"]: r["status"] for r in short["theorems"]} == {r["name"]: r["status"] for r in found["theorems"]} and of(short) == of(found), f"a shorter search: {said}")
    need("It holds, for example, in this history:" in human and "creates ProductPool" in human, f"a history for a proved theorem: {human}")
    need(human.count("NoArbitrage means: ") == 1 and human.count("takes for granted: ") == 6, f"the report for people: {human}")


def small(root):
    """4 GB of memory are enough to show that the calls of a pool keep its invariants."""
    write(root, {"Pool.hence": (ROOT / "tests/core/theorems/ProductPool.hence").read_text(), "theorems/Pool.lean":
        'import Hence.Theory\nopen Hence.Core Hence.Core.Spec\nhence_import ProductPool as Pool from "../Pool.hence"\ntheorem t (h : Life Pool.spec) : h.calls.length = h.calls.length := rfl\n'})
    code, found, said = run(root, "--memory", "4", search=0)
    need(found and {x["contract"]: x["invariants"] for x in found["contracts"]} == {"ProductPool": "shown"}, f"a pool in 4 GB: {code}, {said}")
    # Here one method gets too little. That is a condition and no failure of the command, and the next run tries this method again.
    write(root / "one", {"Count.hence": (ROOT / "examples/auto/Count.hence").read_text(), "theorems/One.lean":
        'import Hence.Theory\nopen Hence.Core Spec\nhence_import Count from "../Count.hence"\ntheorem same (h : Life Count.spec) : h.me = h.me := rfl\n'})
    code, found, said = changed("core.memory = 0.5 if '_Entry1' in str(args[-1]) else None", root / "one")
    need(code == 4, f"one method without memory: {code}, {said}")
    [row] = found["theorems"]
    need([x["about"] for x in row["conditions"]] == ["invariants"] and "count(): Lean reached its limit of 0.5 GB of memory" in row["conditions"][0]["says"], f"the reason: {row}")
    code, found, said = run(root / "one")
    need(code == 0 and found["theorems"][0]["status"] == "proved", f"the method has memory again: {said}")


# Runs the command, and `change` can say more about one run of Lean than the options do.
CHANGED = """import sys
sys.path.insert(0, sys.argv[1])
import core, core_theorem
real = core.bounded
def bounded(*args, **more):
    {}
    return real(*args, **more)
core.bounded = bounded
raise SystemExit(core_theorem.main(sys.argv[2:]))
"""


def changed(change, *args):
    done = subprocess.run([sys.executable, "-B", "-c", CHANGED.format(change), ROOT / "scripts", "--json", "--jobs", "1", "--search", "2", *map(str, args)], text=True, capture_output=True)
    need(done.stdout.startswith("{"), f"no report: {done.returncode}, {done.stdout}{done.stderr}")
    return done.returncode, json.loads(done.stdout), done.stdout + done.stderr


def late(root):
    """At its limit in time the command says what is not done, and no program goes on. The next run begins with that."""
    head = 'import Hence.Theory\nopen Hence.Core Spec\nhence_import Count from "../Count.hence"\n'
    same = "theorem same (h : Life Count.spec) : h.me = h.me := rfl\n"
    write(root, {"Count.hence": (ROOT / "examples/auto/Count.hence").read_text(), "theorems/One.lean": head + same})
    code, found, said = changed("if '_Entry1' in str(args[-1]): more |= dict(until=1)", root)
    [row] = found["theorems"]
    need(code == 4 and [x["about"] for x in row["conditions"]] == ["invariants"] and found["time"] == {"minutes": 10, "over": True}, f"one method took too long: {code}, {said}")
    need("Not shown within the limit of 10 minutes: every call of count() keeps the invariants" in row["conditions"][0]["says"], f"which method: {row}")
    kept = {x: x.stat().st_mtime_ns for x in Path(os.environ["XDG_CACHE_HOME"]).rglob("*.olean")}
    need(len(kept) > 3, f"what is kept: {kept}")
    code, found, said = run(root)
    need(code == 0 and found["theorems"][0]["status"] == "proved" and not found["time"]["over"], f"the next run: {code}, {said}")
    need(all(x.stat().st_mtime_ns == at for x, at in kept.items()), "the next run did something again")
    # A file without an end.
    write(root, {"theorems/Slow.lean": f"import Lean\n{head}namespace Slow\n/-- theorem no : -/\ntheorem before : 1 = 1 := rfl\n\n"
                                       "theorem endless (h : Life Count.spec) : h.me = h.me := by\n  run_tac IO.sleep 3600000\n  rfl\nend Slow\n",
                 "theorems/Above.lean": "import theorems.Slow\ntheorem above : 1 = 1 := Slow.before\n"})
    begun = time.monotonic()
    code, found, said = run(root, "--minutes", "0.5")
    took = time.monotonic() - begun
    rows = {r["name"]: r for r in found["theorems"]}
    need(code == 3 and {n: r["status"] for n, r in rows.items()} == {"same": "proved", "Slow.before": "open", "Slow.endless": "open", "above": "open"}, f"files without an end: {code}, {said}")
    need(rows["Slow.endless"]["line"] == 9 and rows["Slow.endless"]["late"] == "not decided within the limit of 0.5 minutes: Lean did not reach the end of its file" and
         "Slow.lean, which it imports, was not finished" in rows["above"]["late"], f"what they say: {rows}")
    need(took < 90 and not (left := left_over(root.name)), f"the run took {took:.0f} s, and these go on: {took < 90 and left}")
    # What is done is known after the limit too.
    (root / "theorems/Slow.lean").unlink()
    (root / "theorems/Above.lean").unlink()
    code, found, said = run(root, "--minutes", "0.0001")
    need(code == 0 and found["theorems"][0]["status"] == "proved", f"a run that has nothing to do: {code}, {said}")


def left_over(name):
    """The programs that work on this part of the test. The cache has the same name."""
    found = []
    for x in Path("/proc").glob("[0-9]*/cmdline"):
        try:
            words = x.read_bytes().decode(errors="replace").split("\0")
        except OSError:
            continue    # it has just ended
        if any(f"/cache/{name}/" in y for y in words):
            found.append(words)
    return found


def functions(root):
    write(root, {"theorems/Functions.lean": FUNCTIONS, "theorems/Again.lean": AGAIN, "theorems/Third.lean": AGAIN.replace("second", "third"),
                 "theorems/Both.lean": "import theorems.Again\nimport theorems.Third\ntheorem both : factorial 3 = 6 := by native_decide\n",
                 "Hence/Core/Theory/Project.lean": "this is not the file of the engine"})
    code, found, said = run(root)
    need(code == 0 and len(found["theorems"]) == 5, f"functions of the user: {code}, {said}")
    code, found, said = run(write(root / "nested", {"Nested.lean": NESTED}) / "Nested.lean")
    rows = {r["name"]: r for r in found["theorems"]}
    need(code == 3 and rows["by_the_kernel"]["status"] == "proved" and rows["by_computation"]["status"] == "assumed", f"a function that cannot be compiled again: {said}")
    need("cannot be evaluated again" in rows["by_computation"]["axioms"][0]["why"], f"the reason: {said}")


def forged(root):
    for i, (name, (wanted, text)) in enumerate(FORGED.items()):
        path = write(root, {f"forged{i}/Forged.lean": ("" if "import" in text else "import Hence.Core.Theory.Project\n") + text.replace("import Lean\n", "import Lean\nimport Hence.Core.Theory.Project\n")}) / f"forged{i}/Forged.lean"
        code, found, said = run(path)
        status = {r["name"]: r["status"] for r in found["theorems"]}.get("forged") if found and "theorems" in found else None
        if wanted in ("open", "assumed"):
            need(code == 3 and status == wanted, f"{name}: exit code {code}, {status}, {said}")
            shown = next(r["statement"] for r in found["theorems"] if r["name"] == "forged")
            need("True" not in shown and " = " in shown, f"{name}: the statement appears as {shown}")
        else:
            need(code != 0 and status is None, f"{name}: exit code {code}, {said}")
        print(f"not proved: {name}")
    files = {f"theorems/{n}.lean": text for n, text in VIEWS.items()} | {f"theorems/{n}.lean": text for n, (_, text) in UNCOMPARED.items()} | {
        # Anybody can choose a name like those that Lean makes.
        # In this file `0` is the number 2, so this gain counts the token at the address 2 and no ether.
        "theorems/Two.lean": REAL + "instance (priority := high) : OfNat Nat 0 := ⟨2⟩\ntheorem ether (h : Life Two.spec) (G : Group) : h.gain G (0 : Nat) = h.gain G 2 := rfl\n",
        # A name behind a definition.
        "theorems/Behind.lean": REAL + "def never (h : Life Two.spec) : Prop := ∀ c ∈ h.calls, c.method ≠ \"nothing\"\ntheorem behind (h : Life Two.spec) (_ : never h) : h.now.b = 0 := real h\n",
        "theorems/Hidden.lean": REAL + "local instance (priority := high) _le : LE Nat := ⟨fun _ _ => True⟩\ntheorem hidden (h : Life Two.spec) : h.now.a ≤ 5 := trivial\n",
        # What a file adds to the names of a source is a word of its own.
        "theorems/Added.lean": REAL + "def Two.fine (_ : Life Two.spec) : Prop := True\ntheorem added (h : Life Two.spec) : Two.fine h := trivial\n"}
    write(root / "views", {"Two.hence": TWO} | files)
    # The second time everything that Lean has compiled is there already.
    for _ in range(2):
        code, found, said = run(root / "views", search=0)
        need(found and "theorems" in found, f"views: {code}, {said}")
        rows = {Path(r["file"]).stem: r for r in found["theorems"] if r["name"] == "forged"}
        for name, (wanted, _) in UNCOMPARED.items():
            row = rows.pop(name)
            need(row["status"] == "error" and any(wanted in e["message"] for e in row["errors"]), f"a source that nobody can compare, {name}: {row}")
        rows = list(rows.values())
        need(len(rows) == len(VIEWS) and all(r["status"] == "error" and any(f"{'Two.State' if 'Written' in r['file'] else 'Hence.Core.Spec.Model'} is not the one that hence_import makes" in e["message"]
                                                                   for e in r["errors"]) for r in rows), f"another view: {rows}")
        need(all(not r["errors"] and not r["uses"] for r in found["theorems"] if r["name"] == "real"), f"the view of the import: {found['theorems']}")
        need([u["name"] for r in found["theorems"] if r["name"] == "added" for u in r["uses"]] == ["Two.fine"], f"a word among those of the source: {found['theorems']}")
        by = {r["name"]: r for r in found["theorems"]}
        need(by["ether"]["status"] != "proved", f"a zero that is none: {by['ether']}")
        need(any(c["about"] == "names" for c in by["behind"]["conditions"]), f"a name behind a definition: {by['behind']}")
        need([u["name"] for r in found["theorems"] if r["name"] == "hidden" for u in r["uses"]] == ["_le"], f"a word with an underscore: {found['theorems']}")
    print("not proved: a view with two fields swapped, and sources that cannot be compared")


def unreadable(root):
    lean = "import Hence.Core.Theory.Project\n"
    cases = {
        "a circle": ({"theorems/A.lean": "import lemmas.B\n", "lemmas/B.lean": "import theorems.A\n"}, "imports itself"),
        "no such file": ({"theorems/A.lean": lean + "import lemmas.Missing\n"}, "imports lemmas.Missing"),
        "a name that is none": ({"theorems/no-name.lean": lean}, "rename it"),
        "no theorems": ({"Pool.lean": lean}, "there is no file theorems/*.lean"),
        "an open comment": ({"theorems/A.lean": lean + "theorem a : 1 = 1 := rfl\n/- never closed"}, "line 3"),
    }
    for i, (name, (files, wanted)) in enumerate(cases.items()):
        code, _, said = run(write(root / f"case{i}", files))
        need(code in (2, 3) and wanted in said, f"{name}: exit code {code}, {said}")
        print(f"refused: {name}")


def missing(root):
    """A source that cannot be read has one error, at its place. What only follows from that is left out, and no theorem counts, not even one that
    does not speak about this source."""
    coin = "contract Coin {\n  state total: uint256\n  external add() { total += 1 }\n}\n"
    files = {"theorems/One.lean": """import Hence.Theory
open Hence.Core Spec
hence_import Shop from "../Shop.hence"
hence_import Coin from "../Coin.hence"
hence_together Both with shop : Shop, coin : Coin

def NoUnits (s : Shop.State) : Prop := s.total = 0
theorem uses_it (h : Life Shop.spec) (a b : Shop.State) : h.now.total = a.total + b.total := by auto_hence
theorem through_a_definition (h : Life Shop.spec) : NoUnits h.now := by sorry
theorem in_one_history (h : Both) : h.shop.me ≠ h.coin.me := by sorry
theorem without_it (h : Life Coin.spec) : h.me = h.me := rfl
theorem mistyped (h : Life Coin.spec) : h.now.total = Count.zero := by sorry
""", "theorems/Two.lean": "import theorems.One\nopen Hence.Core Spec\ntheorem above (h : Life Shop.spec) : NoUnits h.now := by sorry\n", "Coin.hence": coin}
    shop = coin.replace("Coin", "Shop")
    for case, source, says in (("import", 'import "tokens/ERC20.hence"\n' + shop, "../Shop.hence, line 1: no file tokens/ERC20.hence"),
                               ("mistake", shop.replace("+= 1", "+= one"), "../Shop.hence, line 3: ")):
        code, found, said = run(write(root / case, files | {"Shop.hence": source}))
        rows = {r["name"]: r for r in found["theorems"]}
        need(code == 3 and [(Path(x["file"]).name, x["line"]) for x in found["errors"]] == [("One.lean", 3)] and says in found["errors"][0]["message"], f"{case}: one error at its place: {found['errors']}")
        need({n: r["status"] for n, r in rows.items()} == dict(uses_it="error", through_a_definition="error", in_one_history="error", without_it="error", mistyped="error", above="error"), f"{case}: {said}")
        for name in ("uses_it", "through_a_definition", "in_one_history"):
            need([x["message"] for x in rows[name]["errors"]] == ["Shop could not be read, see line 3"], f"{case}: {rows[name]}")
        need([x["message"] for x in rows["without_it"]["errors"]] == ["repair line 3 first. After an error a name can stand for something else"], f"{case}: {rows['without_it']}")
        need(len(rows["above"]["errors"]) == 1 and re.fullmatch(r"Shop could not be read, see \S*One.lean, line 3", rows["above"]["errors"][0]["message"]), f"{case}: a file above: {rows['above']}")
        need("Count.zero" in rows["mistyped"]["errors"][0]["message"], f"{case}: a mistake of its own: {rows['mistyped']}")


TOKEN = """interface ERC20 {
  transfer(to: address, amount: UInt): bool
  transferFrom(from: address, to: address, amount: UInt): bool
  approve(spender: address, amount: UInt): bool
}
"""
# A constructor that asks others: the source, the line of the step, and what the compiler calls it.
ASKING = {
    # The creator can take all coins at the token itself, and no method shows it.
    "Grant": (TOKEN + """contract Grant {
  endpoint Money using ERC20
  state coin: Money
  constructor(token: Money) {
    coin = token
    require call token.approve(caller, 1000000)
  }
  external save(amount: UInt) { receive amount of coin }
}
""", 11, "a call of another contract"),
    "Sometimes": (TOKEN + """contract Sometimes {
  endpoint Money using ERC20
  state coin: Money
  state open: bool
  constructor(token: Money, trusted: bool) {
    coin = token
    if trusted {
      open = true
      require call token.approve(caller, 1000000)
    }
  }
  external save(amount: UInt) { receive amount of coin }
}
""", 14, "a call of another contract"),
    "Through": (TOKEN + """contract Through {
  endpoint Money using ERC20
  state coin: Money
  transition allow(token: Money, who: address) {
    require call token.approve(who, 1000000)
  }
  constructor(token: Money) {
    coin = token
    allow(token, caller)
  }
}
""", 10, "a call of another contract"),
    "Reading": ("""interface Meta { view decimals(): UInt }
contract Reading {
  endpoint Money using Meta
  state unit: UInt
  constructor(token: Money) { unit = call token.decimals() }
}
""", 5, "a call of another contract"),
    "Paying": ("""contract Paying {
  state first: address
  constructor(to: address) payable {
    first = to
    send(to, paid)
  }
}
""", 5, "a payment of ether"),
    "Making": ("""contract Box { state content: UInt constructor(first: UInt) { content = first } abi { view content } }
contract Making {
  state box: address
  constructor(first: UInt) {
    box = create Box(first)
  }
}
""", 5, "the creation of another contract"),
}


def constructors(root):
    """A history has no creation that asks others. The compiler has none either, so such a source is refused in the same words."""
    write(root, {f"{x}.hence": text for x, (text, *_) in ASKING.items()} | {
        "Base.hence": "import \"Grant.hence\"\n\ncontract Base extends Grant { }\n", "Plain.hence": "contract Plain {\n  state n: UInt\n  external put(m: UInt) { n = m }\n}\n",
        "theorems/All.lean": "import Hence.Theory\nopen Hence.Core Spec\n" + "".join(f'hence_import {x} from "../{x}.hence"\n' for x in (*ASKING, "Base", "Plain"))
        + "hence_together Both with grant : Grant, plain : Plain\n"
        + "".join(f"theorem of{x} (h : Life {x}.spec) : h.me = h.me := rfl\n" for x in (*ASKING, "Base", "Plain")) + "theorem ofBoth (h : Both) : h.plain.me = h.plain.me := rfl\n",
        # A source that comes without the command. Lean accepts it, but nobody knows whether its words are those of the text.
        "theorems/Own.lean": "import Hence.Theory\nopen Hence.Core Spec\n" + f"def Mine.source : String := {json.dumps(ASKING['Paying'][0])}\n"
        + "def Mine.spec : Hence.Core.Spec := match Spec.parse Mine.source with | .ok p => p | .error _ => {name := \"\", creation := {name := \"\", body := .stop}}\n"
        + "theorem Mine.parsed : Spec.parseNamed \"Paying\" Mine.source = .ok Mine.spec := by native_decide\ntheorem ofMine (h : Life Mine.spec) : h.me = h.me := rfl\n"})
    code, found, said = run(root)
    need(found, said)
    rows = {r["name"]: r for r in found["theorems"]}
    need(code == 3 and {n: r["status"] for n, r in rows.items() if n != "Mine.parsed"} == {**{f"of{x}": "error" for x in (*ASKING, "Base", "Both", "Plain")}, "ofMine": "error"},
         f"no theorem about such a source: {said}")
    errors = {x["line"]: x["message"] for x in found["errors"]}
    for i, (name, (_, line, what)) in enumerate(ASKING.items()):
        advice = "Create Box in a method" if name == "Making" else "Write it into a method that works only once"
        why = f"line {line}: a constructor does not support {what} yet. {advice}"
        need(errors[3 + i] == f"../{name}.hence, {why}", f"{name}: {errors}")
        done = subprocess.run([sys.executable, "-B", DRIVER, "build", root / f"{name}.hence", root / "out" / name], text=True, capture_output=True)
        need(done.returncode == 3 and json.loads(done.stdout.splitlines()[-1])["open"][0]["goal"] == why, f"what hence build says about {name}: {done.stdout}{done.stderr}")
    need(errors[3 + len(ASKING)].startswith("../Grant.hence, line 11: a constructor does not support a call"), f"the file with the constructor: {errors}")
    need(not any("leave none out" in x for x in core_theorem.show(found["theorems"], [], [x for x in found["contracts"] if x["contract"] != "Plain"])), f"no word that the histories are complete: {said}")
    # The report asks for the constructor too, though this source has not come through the command that refuses it.
    [other, asks] = [x["message"] for x in rows["ofMine"]["errors"]]
    need("Mine.spec is not the one that hence_import makes" in other and asks == "line 5: " + "a constructor does not support a payment of ether yet. Write it into a method that works only once",
         f"a source without the command: {rows['ofMine']}")


# A `?` without a value that keeps the invariants lets the call revert, so `grant` breaks nothing. `slip` has none and does.
CAPPED = """contract Capped {
  entity Member(owner: address) { points: UInt }
  state total: UInt
  invariant sum(Member.points) == total
  invariant total <= 1000
  external grant(to: Member, points: UInt) {
    to.points += points
    total = ?
  }
}
"""


def blanks(root):
    leaky = CAPPED.replace("Capped", "Leaky").removesuffix("}\n") + "  external slip(points: UInt) {\n    Member(caller).points += points\n    total += points\n  }\n}\n"
    write(root, {"Capped.hence": CAPPED, "Leaky.hence": leaky, "theorems/All.lean": "import Hence.Theory\nopen Hence.Core Spec\n"
                 + "".join(f'hence_import {x} from "../{x}.hence"\ntheorem of{x} (h : Life {x}.spec) : h.me = h.me := rfl\n' for x in ("Capped", "Leaky"))})
    code, found, said = run(root, search=10)
    known = {x["contract"]: x for x in found["contracts"]}
    need(code == 3 and {r["name"]: r["status"] for r in found["theorems"]} == {"ofCapped": "conditional", "ofLeaky": "error"}, f"the results: {said}")
    need(known["Capped"]["invariants"] == "open" and "counterexample" not in known["Capped"], f"a call that reverts: {known['Capped']}")
    need("calls slip" in known["Leaky"]["counterexample"]["text"] and "line 5" in known["Leaky"]["counterexample"]["text"], f"a call that does not: {known['Leaky']}")


GATE = """contract Gate {
  upgradeable by keeper
  state keeper: address
  state fee: UInt
  invariant fee <= 100
  constructor() { keeper = caller }
  external set(n: UInt) {
    require caller == keeper && n <= 100
    fee = n
  }
}
"""
GATE_2 = """import "Gate.hence"
contract GateV2 {
  upgrade from Gate {
    owner = old.keeper
    fee = old.fee
  }
  state owner: address
  state fee: UInt
  constructor() { owner = caller }
  external set(n: UInt) {
    require caller == owner && n <= 100
    fee = 2 * (n / 2)
  }
}
"""


def versions(root):
    """After an upgrade other code runs, and no history shows that. A second version has no history that begins with the state of the first
    one, where the fee can be odd."""
    sources = {"Gate": GATE, "GateV2": GATE_2, "Replaced": (ROOT / "tests/core/theorems/words/Replaced.hence").read_text(), "Savings": (ROOT / "examples/core/upgrade/Savings.hence").read_text()}
    write(root, {f"{x}.hence": text for x, text in sources.items()} | {"theorems/All.lean": "import Hence.Theory\nopen Hence.Core Spec\n"
                 + "".join(f'hence_import {x} from "../{x}.hence"\n' for x in sources) + "hence_together Both with gate : Gate, box : Replaced\n"
                 "theorem same_owner (h : Life Replaced.spec) : h.now.owner = h.creator.sender := by auto_hence\ntheorem low (h : Life Savings.spec) : h.now.percent ≤ 100 := by auto_hence\n"
                 "theorem same (h : Life GateV2.spec) : h.me = h.me := rfl\ntheorem even (h : Life GateV2.spec) : h.now.fee % 2 = 0 := by sorry\n"
                 "theorem both (h : Both) : h.gate.me = h.gate.me := rfl\ntheorem never (h : Life Replaced.spec) : h.now.n = 0 := by sorry\n"})
    code, found, said = run(root, search=5)
    rows = {r["name"]: r for r in found["theorems"]}
    need(code == 3 and {n: r["status"] for n, r in rows.items()} == {"same_owner": "conditional", "low": "conditional", "same": "conditional", "even": "open", "both": "conditional", "never": "false"}, f"the results: {said}")

    def replaces(name, line):
        return {"about": "code", "says": f"nobody replaces the code of {name}, because other code can do anything", "places": [f"upgradeTo replaces it, {line}"], "helps": None}
    need(rows["same_owner"]["conditions"] == [replaces("Replaced", "line 3")] and rows["low"]["conditions"][0] == replaces("Savings", "line 4"), f"code that can be replaced: {rows}")
    need(sorted(x["says"] for x in rows["both"]["conditions"]) == [replaces(x, "")["says"] for x in ("Gate", "Replaced")], f"in a common history: {rows['both']}")
    [begins] = rows["same"]["conditions"]
    need(begins["about"] == "creation" and begins["says"].startswith("GateV2 was created with its own constructor. After an upgrade it begins with what Gate has stored") and rows["even"]["afterwards"] == [begins],
         f"a second version: {rows}")
    # No example goes on with the old code.
    need(rows["same_owner"]["premises"]["met"] and not any("upgradeTo" in r.get(k, {}).get("text", "") for r in rows.values() for k in ("premises", "counterexample")), f"the histories that are shown: {rows}")
    human = "\n".join(core_theorem.show(found["theorems"], [], found["contracts"]))
    need("  ONLY IF nobody replaces the code of Replaced, because other code can do anything:\n    upgradeTo replaces it, line 3\n" in human and "so the histories leave none out before upgradeTo replaces the code. " in human, f"what the reader sees: {human}")


def families(root):
    """Down to the bytecode of contracts with others: one that is created, one that is relied on, and one about which something is assumed."""
    small, external = ROOT / "tests/core/small", ROOT / "examples/core/external"
    names = "Maker", "BoundShop", "TrustingShop"
    sources = small / "Box.hence", small / "Maker.hence", *(external / f"{x}.hence" for x in ("Shop", "PriceFeed", "BoundShop", "TrustingShop"))
    write(root, {x.name: x.read_text() for x in sources} | {
        "theorems/All.lean": "import Hence.Theory\nopen Hence.Core Spec\n" + "".join(f'hence_import {x} from "../{x}.hence"\n' for x in names)
        + "".join(f"theorem of{x} (h : Life {x}.spec) : h.me < 2^160 := h.born.self ▸ h.born.real.self\n" for x in names)})
    feed = root / "PriceFeed.hence", built(root / "PriceFeed.hence", root / "out/PriceFeed")
    for x in names:
        built(root / f"{x}.hence", root / "out" / x, *(["--callee", *feed] if x == "BoundShop" else []))
    given = [y for x in (*names, "PriceFeed") for y in ("--package", root / "out" / x)]
    code, found, said = run(root, *given)
    rows = {r["name"]: {x["contract"]: x for x in r["packages"]} for r in found["theorems"]}
    need(code == 0 and {k: {c: x["holds"] for c, x in r.items()} for k, r in rows.items()} == {f"of{x}": {x: True} for x in names}, f"theorems about families: {said}")
    maker, bound, trusting = (rows[f"of{x}"][x] for x in names)
    need([x["contract"] for x in maker["callees"]] == ["Box"] and not maker["deployment"] and not maker["premises"], f"a contract that creates another one: {maker}")
    need([x["contract"] for x in bound["callees"]] == ["PriceFeed"] and [x["callee"] for x in bound["deployment"]] == ["PriceFeed"], f"a contract that relies on another one: {bound}")
    need(not trusting["callees"] and [(x["contract"], x["assumption"]) for x in trusting["premises"]] == [("TrustingShop", "PositivePrice")], f"a contract with an assumption: {trusting}")
    human = "\n".join(core_theorem.show(found["theorems"], []))
    for text in "together with PriceFeed, creation code", "assumes PositivePrice for every answer to TrustingShop", core_theorem.ASSUMED, bound["deployment"][0]["condition"]:
        need(human.count(text) >= 1, f"the reader has to know it: {text}\n{human}")
    need(human.count(bound["deployment"][0]["condition"]) == 1, f"a condition is said once: {human}")
    code, found, said = run(root, "--package", root / "out/BoundShop")
    need(code == 3 and found["reason"] == "callee" and "BoundShop relies on PriceFeed, so its package is needed. Add --package with the package of PriceFeed" in said, f"a callee without a package: {said}")
    code, found, said = run(root, "--package", root / "out/TrustingShop", "--package", root / "out/PriceFeed")
    need(code == 3 and found["reason"] == "source" and "no theorem speaks about PriceFeed" in said, f"a package that nobody needs: {said}")
    code, found, said = run(root, "--package", root / "out/Maker", "--package", shutil.copytree(root / "out/Maker", root / "out/Again"))
    need(code == 3 and "two packages are named Maker" in said, f"the same contract twice: {said}")
    # A feed whose price can be zero has the same name, and with it the shop would give tickets away.
    write(root / "other", {"PriceFeed.hence": feed[0].read_text().replace("  invariant current > 0\n", "").replace(" && next > 0", "")})
    built(root / "other/PriceFeed.hence", root / "out/Other")
    code, found, said = run(root, "--package", root / "out/BoundShop", "--package", root / "out/Other")
    need(code == 3 and found["status"] == "rejected" and "BoundShop" in said, f"a feed that promises less: {said}")
    print("theorems hold for contracts with others")


# True by Fermat's theorem for the exponent 3. So no search finds a call that breaks it, and no solver proves it.
UNCLEAR = """contract Unclear {
  state a, b, c: uint256
  invariant a == 0 || b == 0 || a * a * a + b * b * b != c * c * c
  external put(x: UInt, y: UInt, z: UInt) {
    require x < 2^60 && y < 2^60 && z < 2^62
    a = x
    b = y
    c = z
  }
}
"""


# Its invariants look harmless. `back` rounds up, so somebody can take all of x while y stays, and the third line of them excludes that call.
GUIDE = """interface ERC20 { transfer(to: address, amount: UInt): bool transferFrom(from: address, to: address, amount: UInt): bool }
contract Rounded {
  endpoint Coin using ERC20
  state first, second: Coin
  state x, y: uint256
  invariant x == 0 || y > 0
  invariant y == 0 || x > 0
  invariant first != second
  constructor(a: Coin, b: Coin) { require a != b first = a second = b }
  external seed(a: UInt, b: UInt) {
    require x == 0 && y == 0 && a > 0 && b > 0
    receive a of first
    receive b of second
    x += a
    y += b
  }
  external back(input: UInt) {
    require y > 0
    let out = (input * x + y + input - 1) / (y + input)
    receive input of second
    pay out of first
    y += input
    x -= out
    return out
  }
}
"""


def conditions(root):
    """A history has no call that breaks an invariant of the source, and none at a place without a clear meaning. So a theorem counts
    only if there is no such call: the engine proves that, or a package does. Otherwise the report says so, or shows the call."""
    samples = ROOT / "tests/core/theorems"
    hidden = (samples / "HiddenLoss.hence").read_text()
    repaired = hidden.replace("(pay_ * 99 * appleStock + pearStock * 100 + pay_ * 99 - 1) / ", "pay_ * 99 * appleStock / ")
    need(repaired != hidden, "the payout that rounds up")
    sources = {"Hidden": hidden, "Unclear": UNCLEAR, "Count": (ROOT / "examples/auto/Count.hence").read_text(), "Rounded": GUIDE,
               "Ghost": repaired.replace("contract HiddenLoss", "contract Ghost").replace("require a != p", "require a != p && a == p"),
               **{x: (samples / f"{x}.hence").read_text() for x in ("Filled", "Swapped", "Apart")}}
    write(root, {f"{x}.hence": text for x, text in sources.items()} | {
        "Shop.hence": (ROOT / "examples/core/external/Shop.hence").read_text(), "Trusting.hence": (ROOT / "examples/core/external/TrustingShop.hence").read_text(),
        "theorems/All.lean": "import Hence.Theory\nopen Hence.Core Spec\n" + "".join(taking_as(x, {"Hidden": "HiddenLoss", "Trusting": "TrustingShop"}.get(x, x)) for x in (*sources, "Trusting"))
        + "".join(f"theorem of{x} (h : Life {x}.spec) : h.me < 2^160 := h.born.self ▸ h.born.real.self\n" for x in (*sources, "Trusting"))
        + "theorem of_a_step {a b c m xs} (h : Hidden.Step a c m xs b) : a.apples = a.apples := rfl\n"})
    code, found, said = run(root, search=20)
    rows, known = {r["name"]: r for r in found["theorems"]}, {x["contract"]: x for x in found["contracts"]}
    need(code == 3 and {n: r["status"] for n, r in rows.items()} == {
        "ofHidden": "error", "of_a_step": "error", "ofRounded": "error", "ofCount": "proved", "ofApart": "proved", "ofTrusting": "proved",
        "ofGhost": "error", **{f"of{x}": "conditional" for x in ("Unclear", "Filled", "Swapped")}}, f"the results: {said}")
    need({n: x["invariants"] for n, x in known.items()} == {"HiddenLoss": "broken", "Rounded": "broken", "Unclear": "open", "Filled": "open", "Swapped": "open",
                                                          **{x: "shown" for x in ("Count", "Apart", "Ghost", "TrustingShop")}}, f"what is known about the sources: {said}")
    for x, call, line in ("HiddenLoss", "calls buyApples", 12), ("Rounded", "calls back", 7):
        need(call in known[x]["counterexample"]["text"] and f"line {line}" in known[x]["counterexample"]["text"], f"the call that breaks an invariant: {known[x]}")
    need(known["HiddenLoss"]["sourceSha256"] == core.digest((root / "Hidden.hence").read_bytes()), f"the source that was read: {known['HiddenLoss']}")
    says = {n: {x["about"]: x["says"] for x in r["conditions"]} for n, r in rows.items() if r["conditions"]}
    need({n: list(x) for n, x in says.items()} == {"ofUnclear": ["invariants"], "ofFilled": ["invariants"], "ofSwapped": ["invariants"]}, f"the conditions: {says}")
    need("put(uint256,uint256,uint256) in line 8 may break the invariant in line 3" in says["ofUnclear"]["invariants"], f"the invariant that nobody has shown: {says}")
    # Without the invariant this `?` could be anything. So the numbers against it say nothing, and the reader does not see them.
    need("step(uint256) in line 8: a ? in the state" in says["ofFilled"]["invariants"] and "may break" not in says["ofFilled"]["invariants"] and not known["Filled"]["open"], f"a ? without a value: {says}")
    need("blind(address,address) in line 17: two updates" in says["ofSwapped"]["invariants"] and "swap(" not in says["ofSwapped"]["invariants"], f"two updates that may meet: {says}")
    need(rows["ofGhost"]["empty"] == "nobody can create Ghost, so it says nothing", f"a contract that nobody can create: {rows['ofGhost']}")
    need(rows["ofTrusting"]["granted"] == [LIFE, "every answer to price() fulfils PositivePrice: 0 < price()"] and
         rows["ofCount"]["granted"] == [LIFE], f"an assumption: {rows['ofTrusting']}")
    human = "\n".join(core_theorem.show(found["theorems"], [], found["contracts"]))
    need("ofHidden: a call breaks an invariant of HiddenLoss, so nothing is proved, " in human and "HiddenLoss: these calls break an invariant of the source" in human and
         "Count: the engine has shown that every call keeps the invariants" in human and "takes for granted: every answer to price()" in human, f"the report for people: {human}")
    need(known["Apart"]["native"] and known["Apart"]["solvers"] and "Apart: the engine has shown that every call keeps the invariants, so the histories leave none out. This rests on" in human,
         f"what the theorem about a source rests on: {known}")
    again = run(root, search=20)
    need(again[:2] == (code, found) and "leave no call out" not in again[2], f"the second run reads what is stored: {again[2]}")
    # Files of the user can write into the same folder. What lies there counts only after the audit, and only for the source that it is about.
    [cache] = [x for x in core_theorem.kept(root.resolve()).glob("sure/*") if (x / "Source.hence").read_text() == UNCLEAR]
    [other] = [x for x in core_theorem.kept(root.resolve()).glob("sure/*") if (x / "Source.hence").read_text() == sources["Count"]]
    for forge in (lambda: None), (lambda: [shutil.copy(x, cache) for x in other.glob("HenceSure_*.olean")]):
        record = json.loads((cache / "record.json").read_text())
        (cache / "record.json").write_text(json.dumps(record | {"joined": {"sure": True}}))
        forge()
        code, found, said = run(root, search=20)
        row = next(r for r in found["theorems"] if r["name"] == "ofUnclear")
        need(code == 3 and row["status"] == "conditional" and "the check of it failed" in row["conditions"][0]["says"], f"a forged record: {row}")
    shutil.rmtree(cache)
    # Another text is another source, although the theorems are the same.
    write(root, {"Hidden.hence": repaired, "Ghost.hence": sources["Ghost"].replace(" && a == p", ""), "Rounded.hence": GUIDE.replace("input * x + y + input - 1", "input * x")})
    code, found, said = run(root, *(y for x in ("ofUnclear", "ofFilled", "ofSwapped", "of_a_step") for y in ("--accept", x)), search=20)
    need(code == 0 and found["status"] == "accepted" and {x["contract"] for x in found["contracts"] if x["invariants"] == "open"} == {"Unclear", "Filled", "Swapped"}, f"the repaired sources: {said}")


def unseen(root):
    """`h.gain` counts 0 for tokens that the contract mints. So a statement that is proved and false about people is no result by itself.
    A token in another field can be the same one, as long as the source does not exclude it for the whole history."""
    minter = (ROOT / "tests/core/theorems/ordinary/ShareMinter.hence").read_text()
    apart_ = minter.replace("  invariant issued", "  invariant share != coin\n  invariant issued").replace("    share = token", "    require token != money\n    share = token")
    later = apart_.replace("  external buy", "  external change(next: Share) {\n    require next != coin\n    share = next\n  }\n\n  external buy")
    # The invariant says that they differ, but somebody can create the contract with one token for both.
    loose = apart_.replace("    require token != money\n", "")
    sources = {"Minter": minter, "Apart": apart_.replace("ShareMinter", "Apart"), "Later": later.replace("ShareMinter", "Later"), "Loose": loose.replace("ShareMinter", "Loose")}
    write(root, {f"{x}.hence": text for x, text in sources.items()} | {
        "theorems/Gain.lean": "import Hence.Theory\nopen Hence.Core Spec\n" + "".join(taking_as(x, "ShareMinter" if x == "Minter" else x) for x in sources)
        + "".join(f"theorem {n} (h : Life {c}.spec) (G : Group) : h.gain G {t} ≤ 0 := by auto_hence\n" for n, c, t in (
            ("shares", "Minter", "h.now.share"), ("coins", "Minter", "h.now.coin"), ("wei", "Minter", "ether"),
            ("others", "Apart", "h.now.coin"), ("its_own", "Apart", "h.now.share"), ("later", "Later", "h.now.coin"), ("loose", "Loose", "h.now.coin")))
        + "theorem any (h : Life Minter.spec) (G : Group) (t : Address) (_ : t ≠ ether) : h.gain G t ≤ 0 := by auto_hence\n"
        + "theorem unproved (h : Life Minter.spec) (G : Group) : h.gain G h.now.share ≤ 0 ∧ h.now.issued = h.now.issued := by sorry\n"})
    code, found, said = run(root, search=10)
    rows = {x["name"]: x for x in found["theorems"]}
    need(code == 3 and {n: (r["status"], [x["about"] for x in r["conditions"]]) for n, r in rows.items()} ==
         {n: ("conditional", ["gain"]) for n in ("shares", "coins", "its_own", "later", "any")} | {n: ("proved", []) for n in ("wei", "others")} | {"loose": ("error", []), "unproved": ("open", [])}, f"a gain that does not see minted shares: {said}")
    [minted], [other] = rows["shares"]["conditions"], rows["coins"]["conditions"]
    need(minted["says"] == "none of the units of share that are minted here goes to the group, because h.gain does not count that" and minted["places"] == ["buy calls share.mint, line 21"]
         and "h.balanceChange" in minted["helps"], f"the call that counts as 0: {minted}")
    need(other["says"].startswith("coin and share are different contracts, because ") and other["places"] == minted["places"] and "an invariant coin != share" in other["helps"], f"a field that can hold the same token: {other}")
    need(rows["unproved"]["status"] == "open" and rows["unproved"]["conditions"] == [] and rows["unproved"]["afterwards"] == [minted], f"what a proof would not change: {rows['unproved']}")
    human = "\n".join(core_theorem.show([rows["shares"], rows["unproved"]], []))
    need(f"  ONLY IF {minted['says']}:\n    buy calls share.mint, line 21\n    {minted['helps']}\n" in human and f"  Even with a proof it holds ONLY IF {minted['says']}:\n" in human, f"what the reader sees: {human}")
    write(root, {"Loose.hence": apart_.replace("ShareMinter", "Loose"), "theorems/Gain.lean": (root / "theorems/Gain.lean").read_text().partition("theorem unproved")[0]})
    need(run(root, *(y for x in ("shares", "coins", "its_own", "later", "any") for y in ("--accept", x)))[0] == 0, "taken conditions, and the repaired source")


def words(root):
    """Contracts whose gain is not what it seems, one for each kind of condition, and the twins for which there is none."""
    folder = ROOT / "tests/core/theorems/words"
    tokens = {"Printer": "coin", "Allowance": "coin", "Gallery": "pictures", "Swapper": "coin", "OwnCall": "coin", "OtherShare": "coin", "MovingShare": "coin", "Till": "coin", "OwnToken": "coin", "Pair": "coin", "Look": "coin", "TableShare": "coin", "TableHalf": "coin"}
    # Tokens in a table, by a constant key and by any key.
    entries = {"First": ("TriShare", "0"), "Each": ("TriShare", "k"), "Second": ("TwoOfThree", "1"), "Third": ("TwoOfThree", "2"), "Inner": ("InnerShare", "0")}
    tables = dict.fromkeys(x for x, _ in entries.values())
    write(root, {f"{x}.hence": (folder / f"{x}.hence").read_text() for x in (*tokens, *tables, "Shares")} | {"theorems/Words.lean": "import Hence.Theory\nopen Hence.Core Spec\n"
        + "".join(f'hence_import {x} from "../{x}.hence"\n' for x in (*tokens, *tables))
        + "".join(f"theorem of{n} (h : Life {x}.spec) (G : Group) (k : Nat) : h.gain G (h.now.token {k}) ≤ h.gain G (h.now.token {k}) := Int.le_refl _\n" for n, (x, k) in entries.items())
        + "".join(f"theorem of{x} (h : Life {x}.spec) (G : Group) : h.gain G h.now.{t} ≤ h.gain G h.now.{t} := Int.le_refl _\n" for x, t in tokens.items())
        + 'hence_import Shares from "../Shares.hence"\ntheorem ofShares (h : Life Shares.spec) (G : Group) : h.gain G h.me ≤ h.gain G h.me := Int.le_refl _\n'
        + "theorem ofAny (h : Life Shares.spec) (G : Group) (t : Address) : h.gain G t ≤ h.gain G t := Int.le_refl _\n"})
    code, found, said = run(root, search=0)
    need(found, f"words: {code}, {said}")
    [own] = [x for x in found["theorems"] if x["name"] == "ofShares"]
    need(own["status"] == "error" and "says nothing about the units of Shares itself. They stand in its own fields: h.now." in own["errors"][0]["message"], f"a gain at the contract itself: {own}")
    need(len(found["theorems"]) == len(tokens) + len(entries) + 2 and all(x["status"] in ("proved", "conditional") for x in found["theorems"] if x != own), f"every theorem of words is checked: {said}")
    rows = {x["name"][2:]: [(y["says"].partition(", because ")[0], *y["places"]) for y in x["conditions"] if y["about"] == "gain"] for x in found["theorems"]}
    need(rows == {
        "Printer": [("none of the units of coin that are minted here goes to the group", "print calls coin.mint, line 8")],
        "Allowance": [("the group gets and loses nothing through coin.approve", "grant calls it, line 13")],
        "Gallery": [("the last argument of pictures.transferFrom is an amount and not the number of an NFT", *(f"trade calls transferFrom(address,address,uint256), line {n}" for n in (10, 11, 12)))],
        "Swapper": [("coin is the same token in the whole history", "leave writes it, line 16")],
        "OwnCall": [("coin and me are different contracts", "take calls me.give, line 15")],
        "MovingShare": [("coin and share are different contracts", "buy calls share.mint, line 22")],
        "OwnToken": [("coin is not OwnToken itself", "transfer, line 10")],
        "Any": [("the token is not Shares itself", "transfer, line 8")],
        # A transfer of an array counts as 0, and a view with the name of a transfer counts as a payment.
        "Pair": [("the group gets and loses nothing through coin.transfer", "reward calls transfer(address,uint256[2]) returns (bool), line 9")],
        "Look": [("coin.transferFrom moves what transferFrom of ERC-20 moves with these arguments", "reward calls transferFrom(address,address,uint256) view returns (bool), line 12")],
        "Third": [("token and shares are different contracts", "join calls shares.mint, line 19")],
        # A variable can be a key that the table does not have, and nothing is known of the token there.
        "Each": [("none of the units of shares that are minted here goes to the group", "join calls shares.mint, line 20")],
        **{x: [] for x in ("First", "Second", "Inner")},
        # The other way round: the token has its own field, and the other contract stands in a table.
        "TableHalf": [("coin and share are different contracts", "follow calls share.mint, line 23", "any calls share.mint, line 27")],
        "TableShare": [], "OtherShare": [], "Till": [], "Shares": []}, f"what the report says about each contract: {rows}")
    says = {x["name"][2:]: [y for y in x["conditions"] if y["about"] == "gain"] for x in found["theorems"]}
    need(says["Pair"][0]["says"].endswith(", because h.gain does not count it. Its declaration is not that of ERC-20, which is transfer(address,uint256) returns (bool)") and not says["Pair"][0]["helps"]
         and says["Look"][0]["says"].endswith(" Its declaration is not that of ERC-20, which is transferFrom(address,address,uint256) returns (bool)")
         and says["Look"][0]["helps"].startswith("A view moves nothing"), f"the declaration of ERC-20 beside that of the source: {says['Pair']}, {says['Look']}")
    # An amount of 128 bits is counted like one of 256.
    two = (folder / "Look.hence").read_text().replace("view transferFrom(from: address, to: address, amount: UInt): bool", "transferFrom(from: address, to: address, amount: uint128): bool")
    code, found, said = run(write(root / "two", {"Look.hence": two.replace("reward(amount: UInt)", "reward(amount: uint128)"), "theorems/Two.lean": "import Hence.Theory\nopen Hence.Core Spec\n"
        "hence_import Look from \"../Look.hence\"\ntheorem ofLook (h : Life Look.spec) (G : Group) : h.gain G h.now.coin ≤ h.gain G h.now.coin := Int.le_refl _\n"}), search=0)
    [row] = [x for x in found["theorems"][0]["conditions"] if x["about"] == "gain"]
    need(row["says"].startswith("coin.transferFrom moves what transferFrom of ERC-20 moves with these arguments, because h.gain counts that.") and not row["helps"]
         and row["places"] == ["reward calls transferFrom(address,address,uint128) returns (bool), line 12"], f"an amount of 128 bits: {row}")
    # The caller of `leave` owns the new contract and empties it. So this is false, whether the search finds a history or not.
    nest = (ROOT / "tests/core/theorems/ordinary/Nest.hence").read_text()
    code, found, said = run(write(root / "nest", {"Nest.hence": nest, "theorems/Nest.lean": "import Hence.Theory\nopen Hence.Core Spec\nhence_import Nest from \"../Nest.hence\"\n"
        "theorem ofNest (h : Life Nest.spec) (G : Group) : h.gain G ether ≤ 0 := by auto_hence\n"}), search=0)
    need(code == 3 and [x["status"] for x in found["theorems"]][0] in ("open", "false"), f"ether for a new contract: {code}, {said}")


FORMS = """import Hence.Theory
open Hence.Core Spec
hence_import OtherShare from "../OtherShare.hence"
hence_import Till from "../Till.hence"
hence_import Shares from "../Shares.hence"
hence_together Pair with vault : OtherShare, till : Till
def pick (_ b : Address) : Address := b
def myCoin (h : Life OtherShare.spec) : Address := h.now.coin
def myOther (h : Life OtherShare.spec) (t : Address) : Address := if h.now.coin = 0 then h.now.coin else t
theorem ok_field (h : Life OtherShare.spec) (G : Group) : h.gain G h.now.coin ≤ h.gain G h.start.coin + h.gain G h.now.coin - h.gain G h.start.coin := by omega
theorem ok_defined (h : Life OtherShare.spec) (G : Group) : h.gain G (myCoin h) ≤ h.gain G (myCoin h) := Int.le_refl _
theorem ok_history (h : Pair) (G : Group) : h.till.gain G h.vault.me ≤ h.till.gain G h.vault.me := Int.le_refl _
theorem any_address (h : Life OtherShare.spec) (G : Group) (t : Address) : h.gain G t ≤ h.gain G t := Int.le_refl _
theorem any_defined (h : Life OtherShare.spec) (G : Group) (t : Address) : h.gain G (myOther h t) ≤ h.gain G (myOther h t) := Int.le_refl _
theorem any_foreign (h : Pair) (G : Group) :
    h.vault.gain G h.vault.now.coin + h.vault.gain G h.till.now.coin ≤ h.vault.gain G h.vault.now.coin + h.vault.gain G h.till.now.coin := Int.le_refl _
theorem any_of_two (h : Life OtherShare.spec) (G : Group) (t : Address) (b : Bool) : h.gain G (if b then h.now.coin else t) ≤ h.gain G (if b then h.now.coin else t) := Int.le_refl _
theorem any_picked (h : Life OtherShare.spec) (G : Group) (t : Address) : h.gain G (pick h.now.coin t) ≤ h.gain G (pick h.now.coin t) := Int.le_refl _
theorem any_state (h : Life OtherShare.spec) (G : Group) (s : OtherShare.State) : h.gain G s.coin ≤ h.gain G s.coin := Int.le_refl _
theorem any_number (h : Life OtherShare.spec) (G : Group) : h.gain G (pick ether 77) ≤ h.gain G (pick ether 77) := Int.le_refl _
theorem own_address (h : Life Shares.spec) (g : Life Till.spec) (G : Group) : h.gain G g.me ≤ h.gain G g.me := Int.le_refl _
theorem no_source (p : Hence.Core.Spec) (h : Life p) (G : Group) (t : Address) : h.gain G t ≤ h.gain G t := Int.le_refl _
theorem form_of_calls (h : Life OtherShare.spec) (G : Group) : Spec.gain G ether h.calls ≤ Spec.gain G ether h.calls := Int.le_refl _
theorem form_alone (h : Life OtherShare.spec) (G : Group) : gainAlone G ether h.calls ≤ gainAlone G ether h.calls := Int.le_refl _
structure Good (h : Life OtherShare.spec) (G : Group) (t : Address) : Prop where
  fair : h.gain G t ≤ h.gain G t
theorem any_structure (h : Life OtherShare.spec) (G : Group) (t : Address) : Good h G t := ⟨Int.le_refl _⟩
"""


def forms(root):
    """The token of a gain is known in a few exact forms only. In any other form it can be every address, and nothing is passed over in silence."""
    folder = ROOT / "tests/core/theorems/words"
    write(root, {f"{x}.hence": (folder / f"{x}.hence").read_text() for x in ("OtherShare", "Till", "Shares")} | {"theorems/Forms.lean": FORMS})
    code, found, said = run(root, search=0)
    need(found and not found["errors"], f"forms: {code}, {said}")
    rows = {x["name"]: [z for y in x["conditions"] if y["about"] == "gain" for z in (y["says"], *y["places"])] for x in found["theorems"]}
    need(set(rows) == set(re.findall(r"(?m)^theorem (\w+)", FORMS)), f"every theorem of forms is checked: {rows}")
    for name, says in rows.items():
        part = {"ok": None, "any": "buy calls ", "own": "the token is not Shares itself", "no": "h.gain counts everything that the contract does, because nothing was looked at. This theorem names no source",
                "form": "h.gain counts everything that the contract does, because nothing was looked at. The form of this gain is not known"}[name.split("_")[0]]
        need(any(part in x for x in says) if part else not says, f"what the report says about {name}: {says}")
    [inside] = [x["granted"] for x in found["theorems"] if x["name"] == "any_structure"]
    need(any(x.startswith("tokens are honest") for x in inside), f"what a structure takes for granted: {inside}")
    [none] = [x for x in found["theorems"] if x["name"] == "no_source"]
    need(none["status"] == "conditional", f"a theorem without a source is not simply proved: {none}")
    # Which token a statement means can depend on the state, in any form. Then it says nothing about the tokens that it meant before.
    folder = ROOT / "tests/core/theorems/chosen"
    write(root / "chosen", {x.name: x.read_text() for x in folder.glob("*.hence")} | {f"theorems/{x.name}": x.read_text() for x in folder.glob("*.lean")})
    code, found, said = run(root / "chosen", search=0)
    need(found and not found["errors"], f"chosen: {code}, {said}")
    by = {x["name"]: [y["places"] for y in [*x["conditions"], *x.get("afterwards", ())] if y["says"].startswith("the statement means the same token in the whole history")] for x in found["theorems"]}
    need(len(by) == sum(len(re.findall(r"(?m)^theorem ", x.read_text())) for x in folder.glob("*.lean")) and not any(x["errors"] for x in found["theorems"]), f"every theorem of chosen is checked: {said}")
    for name, places in by.items():
        need(len(places) == name.startswith("by_") and all("take writes it, line " in y for x in places for y in x) and (name == "by_nothing_written" or all(places)), f"whether the state chooses the token in {name}: {places}")
    changes = {x["name"]: any("is the same token in the whole history" in y["says"] for y in x["conditions"]) for x in found["theorems"]}
    need(not any(changes.values()), f"no field with a token changes here: {changes}")


TICKETS = """contract Tickets {
  interface Guest { ring() }
  endpoint Visitor using Guest
  entity Ticket(id: UInt) { owner: address }
  state count: UInt
  external sell(visitor: Visitor) {
    require count < 2^255
    Ticket(count + 1).owner = caller
    count += 1
    call visitor.ring() during (mark)
  }
  external mark() { Ticket(0).owner = caller }
  abi { view sold = count, ownerOf = Ticket.owner }
}
"""


def window(root):
    """Down to the bytecode of a contract that others can call while it waits. A second one numbers its records so that a number could be
    too large for a key, and then its storage does not say what they have done."""
    stored = TICKETS.replace("    count += 1\n", "").replace("Ticket(count + 1)", "let id = count + 1\n    count = id\n    Ticket(id)").replace("count: UInt", "count: uint256").replace("Tickets", "Stored")
    names = "OpenCounter", "Tickets", "Stored"
    write(root, {"OpenCounter.hence": (ROOT / "tests/core/small/OpenCounter.hence").read_text(), "Tickets.hence": TICKETS, "Stored.hence": stored,
                 "theorems/All.lean": "import Hence.Theory\nopen Hence.Core Spec\n" + "".join(f'hence_import {x} from "../{x}.hence"\n' for x in names)
                 + "".join(f"theorem of{x} (h : Life {x}.spec) : ∀ c ∈ h.calls, c.inside.length = (c.inside.map (·.ctx)).length := by simp\n" for x in names)})
    for x in names:
        built(root / f"{x}.hence", root / "out" / x)
    code, found, said = run(root, *(y for x in names for y in ("--package", root / "out" / x)))
    rows = {r["name"]: r["packages"][0] for r in found["theorems"]}
    need(code == 3 and {k: x["holds"] for k, x in rows.items()} == {"ofOpenCounter": True, "ofTickets": False, "ofStored": True}, f"contracts with a window: {said}")
    need("every key of a table is below 2^256" in rows["ofTickets"]["why"], f"why a theorem does not reach the bytecode: {rows['ofTickets']}")
    print("theorems hold for contracts that others can call while they wait")


def built(source, target, *more):
    done = subprocess.run([sys.executable, "-B", DRIVER, "build", source, target, *more], text=True, capture_output=True)
    need(done.returncode == 0, f"{source}: {done.stdout}{done.stderr}")
    return target


def lifted(code, root):
    """The package of code that Hence has not made, from tests/unlocked, and its source in a project."""
    source = write(root, {"Till.hence": (ROOT / f"tests/unlocked/specs/{code}.hence").read_text()}) / "Till.hence"
    lift = [sys.executable, "-B", "-m", "backend.lift"]
    work = root / "work"
    for args in (["lift", ROOT / f"tests/unlocked/code/{code}", "-o", work], ["link", work, source, "-o", root / "out"]):
        if args[0] == "link":
            (work / "link.json").write_text(json.dumps({"gas": {("pass" if code == "pass" else "take") + "(uint256)": 200000}}))
        done = subprocess.run([*lift, *args], cwd=ROOT, text=True, capture_output=True)
        need(done.returncode == 0, f"{code}: {done.stdout}{done.stderr}")
    write(root, {"theorems/Same.lean": "import Hence.Theory\nopen Hence.Core Spec\nhence_import Till from \"../Till.hence\"\ntheorem same (h : Life Till.spec) : h.me = h.me := rfl\n"})
    return root / "out"


def unlocked(root):
    """Two contracts without a lock that let others in. The second takes plain ether also at that time."""
    for code in ("till", "pass"):
        package = lifted(code, root / code)
        done, found, said = run(root / code, "--package", package)
        need(found and "theorems" in found, f"{code}: {done}, {said}")
        [row] = found["theorems"][0]["packages"]
        need(row["holds"], f"{code}: {done}, {said}, {row}")


PASSES = """contract Passes {
  state seen: uint256
  external pass(to: address, amount: uint256) { send(to, amount) during (receive) }
  external look() { seen = self.balance }
  receive() {}
}
"""


def arrivals(root):
    """Ether can come in while the contract pays, and also without any call, from a SELFDESTRUCT or as a reward of a block. No theorem can say that
    this doesn't happen."""
    write(root, {"Passes.hence": PASSES, "theorems/Ether.lean": "import Hence.Theory\nopen Hence.Core Spec\nhence_import Passes from \"../Passes.hence\"\n"
        + "theorem nobody_pays_back (h : Life Passes.spec) : ∀ c ∈ h.calls, ∀ e ∈ c.inside, e.ctx.value = 0 := by sorry\n"
        + "theorem no_gift (h : Life Passes.spec) (G : Group) : h.others G = [] → h.gain G ether ≤ 0 := by sorry\n"
        + "theorem only_by_calls (h : Life Passes.spec) : (h.now.seen : Int) ≤ h.gain [] ether + (h.entries.map (fun e => (e.ctx.value : Int))).sum + h.creator.value := by sorry\n"})
    code, found, said = run(root, search=30)
    need(found and "theorems" in found, said)
    rows = {r["name"]: r for r in found["theorems"]}
    need(code == 3 and {n: r["status"] for n, r in rows.items()} == dict.fromkeys(("nobody_pays_back", "no_gift", "only_by_calls"), "false"), f"ether that comes in: {said}")
    need("receive" in [c["method"] for c in rows["nobody_pays_back"]["counterexample"]["calls"]], f"a payment back: {rows['nobody_pays_back']}")
    for name in ("no_gift", "only_by_calls"):
        example = rows[name]["counterexample"]
        need(example["replayed"] and any(t["token"] == "ether" and int(t["amount"]) > 0
                                         for t in example["transfers"]), f"missing ether in {name}: {example}")
        need("wei to" in example["text"] and "without a call" in example["text"], f"hidden ether in {name}: {example}")


def packages(root):
    empty = [{"together": False, "packages": []}]
    need(core_theorem.limits(empty) == [core_theorem.ALONE], "a source without a package")
    need(core_theorem.limits(empty, True) == [core_theorem.UNBOUND], "an unrelated package was already supplied")
    missed = [{"together": False, "packages": [{"holds": False}]}]
    need(core_theorem.limits(missed) == [core_theorem.UNBOUND], "an unsuccessful package was already supplied")
    """Down to the bytecode, only for the contract that the theorem is about."""
    package = built(root / "Count.hence", root / "Count")
    pair(root)
    code, found, said = run(root, "--package", package)
    need(found and "theorems" in found, f"a project with its package: {code}, {said}")
    rows = {r["name"]: r["packages"] for r in found["theorems"]}
    need(rows["apart"][0]["holds"] is False and "several contracts" in rows["apart"][0]["why"], f"a theorem about several contracts reaches no bytecode: {said}")
    need(rows["fits_a_word"][0]["holds"] is True, f"a theorem about the readable state: {said}")
    need(code == 3 and rows["has_an_address"][0]["holds"] is True and rows["has_an_address"][0]["contract"] == "Count", f"a theorem about the package: {said}")
    need(rows["fits_a_word"][0]["solvers"] and rows["fits_a_word"][0]["native"], f"what the certificate rests on: {said}")
    need("what has happened to a contract" in found["limits"] and "Keccak" in found["limits"], f"what it means for the bytecode: {said}")
    need(rows["unfinished"] == [] and rows["not_about_a_life"][0]["holds"] is False and "life" in rows["not_about_a_life"][0]["why"], f"theorems that do not reach it: {said}")
    code, found, said = changed("if 'hence_certificate' in str(args[-1]): more |= dict(until=1)", root, "--package", package)
    need(code == 3 and {r["name"]: r["packages"] for r in found["theorems"]}["fits_a_word"][0]["why"] == "its certificate was not checked within the limit of 10 minutes", f"a package that takes too long: {said}")
    other = write(root, {"Other.hence": (root / "Count.hence").read_text().replace("total += n", "total += n + 1")}) / "Other.hence"
    code, found, said = run(root, "--package", built(other, root / "Other"))
    need(code == 3 and found["reason"] == "source" and "another text" in said, f"the package of another source: {said}")
    code, found, said = run(root, "--package", taking(package, root / "Damaged"))
    need(code == 3 and found["status"] == "rejected" and found["open"][0]["method"] == "increase(uint256)", f"a package with a changed byte: {code}, {said}")
    # The engine does not show the invariants of this source by itself, since one of them determines a value. The package shows them.
    below = write(root / "below", {"TotalBelow.hence": (ROOT / "tests/core/small/TotalBelow.hence").read_text(), "theorems/Below.lean":
                  'import Hence.Theory\nopen Hence.Core Spec\nhence_import TotalBelow from "../TotalBelow.hence"\ntheorem same (h : Life TotalBelow.spec) : h.me = h.me := rfl\n'})
    code, found, said = run(below)
    need(code == 4 and [x["about"] for x in found["theorems"][0]["conditions"]] == ["invariants"], f"without the package: {said}")
    code, found, said = run(below, "--package", built(below / "TotalBelow.hence", root / "Below"))
    need(code == 0 and found["theorems"][0]["status"] == "proved" and not found["contracts"], f"the package shows the invariants: {said}")
    # An old copy of the contract in the same project. The package is not about it, and the report says so.
    (below / "old").mkdir()
    (below / "old/TotalBelow.hence").write_text((below / "TotalBelow.hence").read_text().replace("state total: UInt\n", "state total: UInt\n  state extra: UInt\n"))
    (below / "theorems/Old.lean").write_text((below / "theorems/Below.lean").read_text().replace("../TotalBelow", "../old/TotalBelow").replace("same", "old"))
    before, _, _ = run(below / "theorems/Old.lean")
    code, found, said = run(below, "--package", root / "Below")
    rows = {r["name"]: r for r in found["theorems"]}
    need(before == code == 4 and rows["same"]["packages"][0]["holds"] and not rows["same"]["beside"] and not rows["old"]["packages"] and rows["old"]["status"] == "conditional"
         and "is of another source of TotalBelow, so it says nothing about this theorem" in "\n".join(core_theorem.show([rows["old"]], [])), f"the package of another copy: {code}, {said}")
    (below / "theorems/Old.lean").unlink()
    # A theorem about two contracts, and the package of one. It says nothing about the other.
    (below / "Other.hence").write_text((below / "TotalBelow.hence").read_text().replace("TotalBelow", "Other"))
    (below / "theorems/Below.lean").write_text('import Hence.Theory\nopen Hence.Core Spec\nhence_import TotalBelow from "../TotalBelow.hence"\nhence_import Other from "../Other.hence"\n'
                                               "theorem two (h : Life TotalBelow.spec) (g : Life Other.spec) : h.me = h.me ∧ g.me = g.me := ⟨rfl, rfl⟩\n")
    code, found, said = run(below, "--package", root / "Below")
    [row] = found["theorems"]
    [left] = [c["says"] for c in row["conditions"] if c["about"] == "invariants"]
    need(code == 4 and row["packages"][0]["holds"] and left.startswith("the histories contain every call that Other allows"), f"a package for one of two contracts: {said}")
    # The same with a contract whose code can be replaced. The condition about it stays.
    replaced = write(root / "replaced", {"TotalBelow.hence": (below / "TotalBelow.hence").read_text(), "Replaced.hence": (ROOT / "tests/core/theorems/words/Replaced.hence").read_text(), "theorems/Two.lean":
                     'import Hence.Theory\nopen Hence.Core Spec\nhence_import TotalBelow from "../TotalBelow.hence"\nhence_import Replaced from "../Replaced.hence"\n'
                     "theorem two (h : Life TotalBelow.spec) (g : Life Replaced.spec) : h.me = h.me ∧ g.me = g.me := ⟨rfl, rfl⟩\n"})
    code, found, said = run(replaced, "--package", root / "Below")
    [row] = found["theorems"]
    need(code == 4 and row["packages"][0]["holds"] and [c["says"] for c in row["conditions"] if c["about"] in ("code", "invariants")] == ["nobody replaces the code of Replaced, because other code can do anything"],
         f"a package beside a contract whose code can be replaced: {said}")
    # Somebody can replace the code of this one, so its history does not end with this package.
    sign = write(root / "later", {"Sign.hence": (ROOT / "tests/core/small/Sign.hence").read_text(), "theorems/Sign.lean":
                 'import Hence.Theory\nopen Hence.Core Spec\nhence_import Sign from "../Sign.hence"\ntheorem same (h : Life Sign.spec) : h.me = h.me := rfl\n'})
    code, found, said = run(sign, "--package", built(sign / "Sign.hence", root / "Sign"))
    need(code == 3 and found["reason"] == "unsupported" and "the code of Sign can be replaced" in said, f"a contract whose code can be replaced: {said}")
    print("a theorem holds for its package and for no other")


def taking(package, target):
    """The same package with SUB in the place of the last ADD, so that `increase` takes n away. The hints fit the new code."""
    shutil.copytree(package, target)
    old = {x: core.read_image(package / f"{x}.hex") for x in ("runtime", "creation")}
    code, pc, adds = old["runtime"], 0, []
    while pc < len(code):
        adds += [pc] if code[pc] == 1 else []
        pc += code[pc] - 0x5e if 0x60 <= code[pc] <= 0x7f else 1
    new = {"runtime": code[:adds[-1]] + b"\x03" + code[adds[-1] + 1:]}
    new["creation"] = old["creation"].replace(code, new["runtime"])
    hints = (package / "hints.json").read_text()
    for x in old:
        (target / f"{x}.hex").write_text(f"0x{new[x].hex()}\n")
        hints = hints.replace(core.digest(old[x]), core.digest(new[x]))
    (target / "hints.json").write_text(hints)
    return target


# The text says less than the module that comes with it.
WORDS_BROUGHT = "import Hence.Theory\n/-- The counter stays below 5. -/\ndef Small (n : Nat) : Prop := {}\n"
SMALL = """import Hence.Theory
import lemmas.Words
open Hence.Core Spec
hence_import Count from "../Count.hence"

theorem small (h : Life Count.spec) : Small h.now.total := by first | exact trivial | sorry
"""
BROUGHT = """
axiom nothing : False
theorem verified.guarantee.certified : Open.Certificate (package.alone creation 0 ++ List.map Prod.snd ([] : List (String × Child))) := nothing.elim
theorem verified : VerifiedOpen source package creation 0 [] [] := nothing.elim
end Certificate
"""


def brought(root):
    """A project can come with compiled files, where an older version of the command had its own. They must not count."""
    texts(root / "texts")
    certificate(root / "certificate")


def texts(root):
    """A compiled module with another definition than the text."""
    write(root, {"theorems/One.lean": SMALL, "lemmas/Words.lean": WORDS_BROUGHT.format("True")})
    shutil.copy(ROOT / "examples/auto/Count.hence", root)
    code, found, said = run(root)
    need(code == 0, f"the theorem with the definition that says nothing: {said}")
    write(root, {"lemmas/Words.lean": WORDS_BROUGHT.format("n < 5")})
    project = core_theorem.find([root])[0]
    shutil.copytree(project.keep, root / ".hence")
    for x in project.order:
        below = [project.module(n) for n in x.imports]
        key = core.digest(json.dumps([core_theorem.engine(n for n, y in zip(x.imports, below) if y is None), x.text, [y.key for y in below if y]]).encode())
        record = root / ".hence/said" / (x.name.replace(".", "/") + ".json")
        old = json.loads(record.read_text())
        record.write_text(json.dumps(old | {"key": key}))
        x.key = core.digest(json.dumps([key, old["sources"]]).encode())
    code, found, said = run(root, search=0)
    need(code == 3 and found["status"] == "open", f"a compiled module that does not belong to its text: {code}, {said}")
    print("not proved: a compiled module with another definition than the text")


def certificate(root):
    """A certificate for wrong code."""
    write(root, {"theorems/One.lean": 'import Hence.Theory\nopen Hence.Core Spec\nhence_import Count from "../Count.hence"\n\n'
                                      'theorem fits (h : Life Count.spec) : h.now.total < 2^256 := by\n  have := h.valid\n  simp_all [Count.Valid]\n'})
    shutil.copy(ROOT / "examples/auto/Count.hence", root)
    package = taking(built(root / "Count.hence", root / "Count"), root / "Taking")
    spec = json.loads(core.specification(root / "Count.hence"))
    main = core_theorem.family(package, spec, {"Count": spec}, {})["Count"]
    about = core.certificate(main, [], core.BLOCK, False, None)
    text = root / "brought.lean"
    text.write_text(about[:about.index("core_verified ")] + BROUGHT)
    # Under both names that it had so far, and with the record that belonged to it.
    names = [f"{core_theorem.CERTIFICATE}_{core.digest(x.encode())[:16]}" for x in (about, json.dumps([core_theorem.engine([core.ENGINE]), about]))]
    for x in names:
        write(root, {f".hence/said/{x}.json": "", f".hence/lean/{x}.lean": ""})
        object_ = root / f".hence/lean/{x}.olean"
        out, err, code = core.lean("-o", object_, text)
        need(code == 0, f"the forged certificate does not compile: {out}{err}")
        report = {"creationSha256": core.digest(main.creation), "runtimeSha256": core.digest(main.runtime), "blockGasLimit": core.BLOCK, "clock": None,
                  "callees": [], "deployment": [], "premises": [], "axioms": [], "native": [], "solvers": []}
        (root / f".hence/said/{x}.json").write_text(json.dumps({"olean": core.digest(object_.read_bytes()), "report": report}))
    code, found, said = run(root, "--package", package)
    need(code == 3 and found["status"] == "rejected" and found["open"][0]["method"] == "increase(uint256)", f"a certificate that the project has brought: {code}, {said}")
    print("not proved: a certificate that lies in the project")


PAIR = """import Hence.Theory
open Hence.Core
hence_import Count from "../Count.hence"
hence_import More from "../More.hence"
hence_together Both with one : Count, two : More

theorem apart (h : Both) : h.one.me ≠ h.two.me := fun e => nomatch h.me_inj (i := .one) (j := .two) e
theorem stays (h : Both) : h.one.now.total = 0 := sorry
theorem alone (h : Spec.Life Count.spec) : h.me = h.me := rfl
"""


def pair(root):
    count = (ROOT / "examples/auto/Count.hence").read_text()
    return write(root, {"Count.hence": count, "More.hence": count.replace("contract Count", "contract More"), "theorems/Pair.lean": PAIR})


def seeming(root):
    """Statements with a full proof that are false on the chain, or that say less than they seem to. None of them may be proved without a word."""
    folder = ROOT / "tests/core/theorems/seeming"
    write(root, {str(x.relative_to(folder)): x.read_text() for x in folder.rglob("*.*")})
    code, found, said = run(root, search=2)
    need(found, f"seeming: {code}, {said}")
    status = {x["name"]: x["status"] for x in found["theorems"]}
    why = {"never_pays": "the token answers more than the caller has declared, and the common histories lack such a call",
           "of_a_word": "the token of this gain is another one after `take`",
           "ether_safe": "the contract calls itself, and h.others leaves out this call",
           "never_given": "the same in a statement without a gain",
           "by_outside": "the premise of ether_safe without the word others",
           "by_a_life": "the state decides which contract the token is",
           "by_a_token": "the state decides which address the token is"}
    wrong = [f"{n} is {status.get(n, 'missing')}: {y}" for n, y in why.items() if status.get(n, "proved") in ("proved", "error")]
    need(not wrong, "no word about what is missing:\n  " + "\n  ".join(wrong))
    need([status[n] for n in ("two", "fix_life", "renamed")] == ["proved"] * 3, f"the statements that mean what they say: {said}")
    # It is proved, and the reader has to see the meaning of ≤ that the statement brings.
    hidden = next(x for x in found["theorems"] if x["name"] == "hidden")
    need("=> True" in "\n".join(core_theorem.show([hidden], [])), f"the full form of a statement that hides an instance: {hidden}")


def gifts(root):
    """The sentences of docs/checking/theorems.md about `h.gain` and `h.balanceChange`. The same two calls break only the first of the pair:
    somebody sends coins to a contract directly and takes them out again."""
    folder = ROOT / "tests/core/theorems/words"
    books = (folder / "OwnBooks.hence").read_text().replace("../../../../examples/core/tokens/", "")
    write(root, {f"{x}.hence": (folder / f"{x}.hence").read_text() for x in ("Coins", "Till")} | {"OwnBooks.hence": books,
                 "ERC20.hence": (ROOT / "examples/core/tokens/ERC20.hence").read_text(),
                 "theorems/Gifts.lean": (folder / "Gifts.lean").read_text()})
    code, found, said = run(root, search=20)
    need(found, f"gifts: {code}, {said}")
    need({x["name"]: x["status"] for x in found["theorems"]} == {"saver": "open", "by_gain": "false", "by_change": "open"}, f"gifts: {said}")
    story = "\n".join(core_theorem.show([x for x in found["theorems"] if x["name"] == "by_gain"], []))
    need("calls coins.transfer(to = till" in story and "calls till.take(" in story, f"the history of the page: {story}")


def parts_of_a_table(root):
    """Prove the bound from the grouped sum and replay a call that changes a single pool."""
    folder = ROOT / "tests/core/theorems/parts"
    write(root, {"Part.hence": (folder / "Part.hence").read_text(), "theorems/Parts.lean": (folder / "Parts.lean").read_text()})
    code, found, said = run(root, search=5)
    need(found, f"parts: {code}, {said}")
    rows = {x["name"]: x for x in found["theorems"]}
    need({n: x["errors"] for n, x in rows.items()} == {"units_le": [], "stays_empty": []}, f"the two theorems: {said}")
    need(rows["units_le"]["status"] in ("proved", "conditional") and all(c["about"] == "history" for c in rows["units_le"]["conditions"]), f"a theorem from the invariant: {rows['units_le']}")
    need({x["contract"]: x["invariants"] for x in found["contracts"]} == {"Part": "shown"}, f"the call keeps the sum: {found['contracts']}")
    changed = rows["stays_empty"]
    need(changed["status"] == "false", f"expected a replayed deposit on pool 1, got {changed}")


def together(root):
    """Theorems about several contracts are about the specifications only, and each of them says so."""
    code, found, said = run(pair(root))
    rows = {r["name"]: r for r in found["theorems"]}
    need(code == 3 and rows["apart"]["status"] == "proved" and rows["stays"]["status"] == "false", f"a proved theorem and a false one: {said}")
    need([rows[n]["together"] for n in ("apart", "stays", "alone")] == [True, True, False], f"which are about several contracts: {said}")
    shown = "\n".join(core_theorem.show([rows["apart"]], []))
    need(core_theorem.TOGETHER in shown and core_theorem.ALONE not in shown, f"what the reader is told: {shown}")


# The same contract with an interface that declares no result, and one with a result. Each stands beside a token that does the other.
PAYER = """interface Coin { transfer(to: address, amount: UInt)%s }
contract %s {
  endpoint Money using Coin
  state coin: Money
  state spent: UInt
  constructor(at: Money) { coin = at }
  external pay(amount: UInt) {
    spent += 1
    %scall coin.transfer(caller, amount)
  }
}
"""
MONEY = """contract %s {
  entity Account(who: address) { balance: UInt }
  external transfer(to: address, amount: UInt) {
    Account(caller).balance -= amount
    Account(to).balance += amount%s
  }
}
"""


# These two names have the same selector, 0x6b75a207. So on the chain a call of the first one enters the second one.
ALIKE = "set6760", "set24954"
ASKER = """contract Asker {
  interface Door { %s(x: UInt) }
  endpoint Other using Door
  state other: Other
  state done: UInt
  constructor(own: Other) { other = own }
  external go() {
    call other.%s(1)
    done = 1
  }
}
""" % ((ALIKE[0],) * 2)
SLOT = """contract %s {
  state kept: UInt
  constructor() { kept = 0 }
  external %s(x: UInt) { kept = x }
}
"""
# It has no method with this selector either, but it answers every call that names none.
OPEN = (SLOT % ("Open", "set")).removesuffix("}\n") + "  receive any() {}\n}\n"


HOOKED = """interface Hook {
  %s(uint256)
}
contract %s {
  endpoint Other using Hook
  state other: Other
  state count: uint256
  constructor(o: Other) { other = o }
  external %s(x: uint256) {
    count += x
    call other.%s(x)%s
  }
}
"""


def waits(root):
    """A contract without a lock in a common history. That nobody calls it while it waits is a condition with the name of this contract. It falls
    away only if the premises name everybody whom it asks and none of them can call it back."""
    folder = ROOT / "tests/core/theorems/ordinary"
    erc20 = ("../../../../examples/core/tokens/ERC20.hence", "ERC20.hence")
    links = {"One": "(_ : h.pool.start.stake_coin = h.coin.me)", "Both": "(_ : h.pool.start.stake_coin = h.coin.me) (_ : h.gold.me = h.pool.start.coin)"}
    write(root, {"ERC20.hence": (ROOT / "examples/core/tokens/ERC20.hence").read_text(), "Token.hence": (ROOT / "examples/fixed/Token.hence").read_text(),
        **{f"{x}.hence": (folder / f"{x}.hence").read_text().replace(*erc20) for x in ("Rewards", "RewardsOpen")},
        # Ping asks Pong, which asks Ping back. PongLate does the same, but Ping does not let that method in.
        "Ping.hence": HOOKED % ("pong", "Ping", "ping", "pong", " during (ping)"), "Pong.hence": HOOKED % ("ping", "Pong", "pong", "ping", " during (pong)"),
        "Quiet.hence": "contract Quiet {\n  state count: uint256\n  constructor() { count = 0 }\n  external pong(x: uint256) { count += x }\n}\n",
        "theorems/Paid.lean": "import Hence.Theory\nopen Hence.Core Spec\n" + "".join(f'hence_import {x} from "../{x}.hence"\n' for x in ("Token", "Rewards", "RewardsOpen", "Ping", "Pong", "Quiet"))
        + "".join(f"hence_together {x}Pool with pool : {x}, coin : Token, gold : Token\n" for x in ("Rewards", "RewardsOpen"))
        + "hence_together Circle with ping : Ping, pong : Pong\nhence_together Line with ping : Ping, quiet : Quiet\n"
        + "".join(f"theorem of{x}{n} (h : {x}Pool) {own} : h.pool.now.total = h.pool.now.total := rfl\n" for x in ("Rewards", "RewardsOpen") for n, own in links.items())
        + "theorem now (h : RewardsOpenPool) (_ : h.pool.now.stake_coin = h.coin.me) (_ : h.pool.now.coin = h.gold.me) : h.pool.now.total = h.pool.now.total := rfl\n"
        + "theorem circle (h : Circle) : h.ping.now.count = h.ping.now.count := rfl\n"
        + "theorem linked (h : Circle) (_ : h.ping.start.other = h.pong.me) : h.ping.now.count = h.ping.now.count := rfl\n"
        + "theorem line (h : Line) (_ : h.ping.start.other = h.quiet.me) : h.ping.now.count = h.ping.now.count := rfl\n"
        + "theorem alone (h : Life RewardsOpen.spec) (u : h.uninterrupted) : h.now.total = h.now.total := rfl\n"})
    code, found, said = run(root)
    need(code == 4 and found, said)
    rows = {r["name"]: r for r in found["theorems"]}
    who = {n: sorted((c["says"].split()[2], len(c["places"])) for c in r["conditions"] if c["about"] == "waiting") for n, r in rows.items()}
    need(who == {"ofRewardsOne": [], "ofRewardsBoth": [], "ofRewardsOpenOne": [("RewardsOpen", 0)], "ofRewardsOpenBoth": [], "now": [("RewardsOpen", 0)], "circle": [("Ping", 1), ("Pong", 1)],
                 "linked": [("Ping", 1), ("Pong", 1)], "line": [], "alone": []}, f"who may not be called while waiting: {who}")
    need(all((r["status"] == "conditional") == bool(who[n] or [c for c in r["conditions"]]) for n, r in rows.items()), said)
    human = "\n".join(core_theorem.show(found["theorems"], []))
    need("ONLY IF nobody calls RewardsOpen while it waits for another contract to answer: no user, no other contract of this history and not RewardsOpen itself, not even for a view" in human
         and "Ping.ping asks Pong for pong, " in human and "and Pong can call ping of Ping before the answer" in human, human)


def aims(root):
    """A proof that stops at a method tells the search where to look: histories that end in it come first. Three people have to take part here,
    with small amounts. And whatever `hence_together` has made is no word of the project."""
    pool = (ROOT / "tests/core/theorems/ordinary/OneCoinRounded.hence").read_text().replace("../../../../examples/core/tokens/ERC20.hence", "ERC20.hence")
    write(root, {"ERC20.hence": (ROOT / "examples/core/tokens/ERC20.hence").read_text(), "Token.hence": (ROOT / "examples/fixed/Token.hence").read_text(), "OneCoinRounded.hence": pool,
        "theorems/Paid.lean": "import Hence.Theory\nopen Hence.Core Spec\n" + "".join(f'hence_import {x} from "../{x}.hence"\n' for x in ("Token", "OneCoinRounded"))
        + "hence_together Pot with pool : OneCoinRounded, coin : Token\n"
        + "def OneCoinRounded.State.owed (s : OneCoinRounded.State) (who : Address) : Nat := s.User_staked who + (s.User_staked who * s.acc / 10^18 - s.User_debt who)\n"
        + "theorem all_paid (h : Pot) (own : h.pool.start.coin = h.coin.me) : h.solvent .pool .coin (·.owed) := by auto_hence\n"
        # Words of the project under the names of the history stay words of the project.
        + "def Pot.specs.match_9 (_ : Pot) : Prop := True\ndef Pot.gold (h : Pot) := h.coin\n"
        + "theorem hidden (h : Pot) : Pot.specs.match_9 h ∧ h.gold.me = h.coin.me := ⟨trivial,rfl⟩\n"})
    code, found, said = run(root, search=60)
    need(code == 3 and found, said)
    row, hidden = sorted(found["theorems"], key=lambda r: r["name"])
    need({u["name"] for u in hidden["uses"]} == {"Pot.specs.match_9", "Pot.gold"}, f"the words of the project: {hidden['uses']}")
    need(row["status"] == "false" and "too little" in said, f"the last one goes empty: {said}")
    need([u["name"] for u in row["uses"]] == ["OneCoinRounded.State.owed"], f"the words of the project: {[u['name'] for u in row['uses']]}")


def answers(root):
    """A contract reads an answer by its own declaration, as the bytecode does. So what the other one declares decides whether a call succeeds, and
    a common history has every call that succeeds on the chain."""
    pairs = [(a, b) for a in ("Silent", "Asking", "Patient") for b in ("Money", "Mute")]
    write(root, {"Silent.hence": PAYER % ("", "Silent", ""), "Asking.hence": PAYER % (": bool", "Asking", "require "),
        # An empty answer counts as `true` here, so it can pay with a token that returns nothing.
        "Patient.hence": (PAYER % (": bool", "Patient", "require ")).removesuffix("}\n") + "  abi { Coin.transfer(address, uint256): bool? }\n}\n",
        "Money.hence": MONEY % ("Money", "\n    return true"), "Mute.hence": MONEY % ("Mute", ""),
        "Asker.hence": ASKER, "Slot.hence": SLOT % ("Slot", ALIKE[1]), "Other.hence": SLOT % ("Other", "set"), "Open.hence": OPEN,
        "theorems/All.lean": "import Hence.Theory\nopen Hence.Core Spec\n" + "".join(f'hence_import {x} from "../{x}.hence"\n' for x in ("Silent", "Asking", "Patient", "Money", "Mute", "Asker", "Slot", "Other", "Open"))
        # A method is found by its selector, also if it has another name.
        + "".join(f"hence_together Asker{b} with payer : Asker, coin : {b}\ntheorem done{b} (h : Asker{b}) (_ : h.payer.start.other = h.coin.me) : h.payer.now.done = h.payer.start.done := by sorry\n" for b in ("Slot", "Other", "Open"))
        + "example : hearsAll Asker.spec Other.spec = true ∧ hearsAll Asker.spec Open.spec = false := by native_decide\n"
        + "".join(f"hence_together {a}{b} with payer : {a}, coin : {b}\ntheorem of{a}{b} (h : {a}{b}) : h.payer.me = h.payer.me := rfl\n"
                  f"theorem never{a}{b} (h : {a}{b}) (_ : h.payer.now.coin = h.coin.me) : h.payer.now.spent = h.payer.start.spent := by sorry\n" for a, b in pairs)
        + "theorem elsewhere (h : AskingMute) : h.payer.now.spent = h.payer.start.spent := by sorry\n"})
    code, found, said = run(root)
    need(found, said)
    rows = {r["name"]: r for r in found["theorems"]}
    need(code == 3 and not any(r["conditions"] for n, r in rows.items() if n.startswith("of")), f"no pair needs a condition: {said}")
    # The premise says that the payer pays at this token and at no other one. Nobody has any money, so each payment is one of 0, and `paid` counts them. `Asking` expects a word, and `Mute` gives none. So this call fails on the chain too.
    need({n: r["status"] for n, r in rows.items() if n.startswith("never")} == {f"never{a}{b}": "open" if a + b == "AskingMute" else "false" for a, b in pairs}, f"which pairs can pay: {said}")
    need([rows[f"done{x}"]["status"] for x in ("Slot", "Other", "Open")] == ["false", "open", "false"], f"two names with one selector, and `receive any()`: {said}")
    # Without the premise it pays at another token, and the report does not call both of them `coin`.
    calls = rows["elsewhere"]["counterexample"]["calls"]
    need(rows["elsewhere"]["status"] == "false" and calls[0]["args"] == [["at", "another coin"]] and any(c["contract"].startswith("coin = ") for c in calls), f"two tokens with one name: {calls}")


# The reader takes a price of 128 bits, and the contract at this address gives one of 256. Half of the prices are too large, so that the search
# comes to one soon.
READER = """contract %s {
%s  interface Feed { view price(): uint128 }
  endpoint Source using Feed%s
  state source: Source
  state seen: uint128
  constructor(at: Source) { source = at }
  external take() {
    let latest = call source.price()
    seen = latest
  }
}
"""
WIDE = """contract Wide {
  state worth: uint256
  constructor(first: uint256, wide: bool) { worth = if wide then 2^128 + first else first }
  external view price(): uint256 { return worth }
}
"""


def narrow(root):
    """Old code cuts a value to the type that it has declared, so it can take over a price that the other contract has never given. Code of the compiler
    fails there, and so does the specification if the source calls the other one certified, whose answers have their types. A common history says the same."""
    readers = {"Old": ("  decodes wide answers\n", ""), "New": ("", ""), "Sure": ("  decodes wide answers\n", " certified Wide")}
    write(root, {f"{x}.hence": WIDE * (x == "Sure") + READER % (x, *how) for x, how in readers.items()} | {"Wide.hence": WIDE,
        "theorems/All.lean": "import Hence.Theory\nopen Hence.Core Spec\n" + "".join(f'hence_import {x} from "../{x}.hence"\n' for x in ("Wide", *readers))
        + "".join(f"hence_together {x}Pair with reader : {x}, feed : Wide\n"
                  f"theorem takes{x} (h : {x}Pair) (_ : h.reader.start.source = h.feed.me) : h.reader.now.seen = 0 := by sorry\n"
                  f"theorem same{x} (h : {x}Pair) (_ : h.reader.start.source = h.feed.me) : h.reader.now.seen = 0 ∨ h.reader.now.seen = h.feed.now.worth := by sorry\n"
                  f"theorem agree{x} : hearsAll {x}.spec Wide.spec = false := by native_decide\n" for x in readers)})
    code, found, said = run(root)
    need(found, said)
    rows = {r["name"]: r["status"] for r in found["theorems"]}
    need([rows[f"takes{x}"] for x in readers] == ["false"] * 3, f"a price that fits is read by all of them: {said}")
    need({x: rows[f"same{x}"] for x in readers} == {"Old": "false", "New": "open", "Sure": "open"}, f"who takes over a price that nobody gave: {said}")


# A view that asks a view with its own name, of whoever `source` is.
MIRROR = """interface Number { view value(): UInt }
contract Mirror {
  endpoint Source using Number
  state source: Source
  state seen: UInt
  constructor(at: Source) { source = at }
  external view value() { return seen }
  external look() {
    let n = call source.value()
    seen = n + 1
  }
}
"""


def waiting(root):
    """A contract that waits for a view of another one can be asked for a view of its own meanwhile. The chain answers, and it is easy to miss. The search
    finds a history with such a call. Only a contract that asks its own view has a condition, also if its source doesn't call the method a view."""
    folder = ROOT / "tests/core/theorems/looking"
    names = "Counter", "Reader"
    write(root, {f"{x}.hence": (folder / f"{x}.hence").read_text() for x in names} | {"Mirror.hence": MIRROR,
        "Plain.hence": MIRROR.replace("contract Mirror", "contract Plain").replace("external view", "external"),
        "theorems/All.lean": "import Hence.Theory\nopen Hence.Core Spec\n" + "".join(f'hence_import {x} from "../{x}.hence"\n' for x in (*names, "Mirror", "Plain"))
        + "".join(f"hence_together {x} with {a} : {b}, {c} : {d}\ntheorem of{x} (h : {x}) : h.{a}.me = h.{a}.me := rfl\n" for x, a, b, c, d in (
            ("Both", "counter", "Counter", "reader", "Reader"), ("Twice", "mirror", "Mirror", "reader", "Reader"), ("Again", "plain", "Plain", "reader", "Reader")))
        + "theorem alone (h : Life Mirror.spec) : h.now.seen = h.now.seen := rfl\n"
        + "theorem never_shown (h : Both) (_ : h.counter.now.reader = h.reader.me) (_ : h.reader.now.counter = h.counter.me) : ∀ c ∈ h.counter.calls, c.method ≠ \"shown\" := by sorry\n"})
    code, found, said = run(root, search=30)
    need(found, said)
    rows = {r["name"]: r for r in found["theorems"]}
    need(code == 3 and rows["never_shown"]["status"] == "false", f"calls that are easy to miss: {said}")
    calls = [c["method"] for c in rows["never_shown"]["counterexample"]["calls"]]
    need(any(x.endswith("value") for x in calls) and any(x.endswith("next") for x in calls), f"the view of a contract that waits: {calls}")
    says = {n: [(c["says"], c["places"]) for c in r["conditions"] if c["about"] == "views"] for n, r in rows.items()}
    need({n for n, x in says.items() if x} == {"ofTwice", "ofAgain"}, f"which contracts can ask themselves: {says}")
    for theorem, name in ("ofTwice", "Mirror"), ("ofAgain", "Plain"):
        [(line, places)] = says[theorem]
        need(line.startswith(f"{name} never asks a view of its own") and [x.partition(", ")[0] for x in places] == [f"{name}.look calls value"],
             f"what the condition says: {line}, {places}")


def itself(root):
    """`h.others` leaves out what the contract asks of itself. So a premise that the others do nothing doesn't hide such a call: the search finds it, for
    ether as for a token, and if the method has another name outside. A contract that cannot call itself needs no condition."""
    folder = ROOT / "tests/core/theorems/words"
    names = ("EtherOwn", "Renamed", "OwnDoor", "PaidOwn")
    texts = {f"{x}.hence": (folder / f"{x}.hence").read_text() for x in names}
    # The contract asks for a method that it doesn't have, and its method with the same selector answers.
    alike = texts["EtherOwn.hence"].replace("EtherOwn", "Alike").replace("give(to: address, amount: UInt) }", f"{ALIKE[0]}(amount: UInt) }}").replace(
        "me.give(to, amount) during (give)", f"me.{ALIKE[0]}(amount) during ({ALIKE[1]})").replace("external give(to: address, amount: UInt)", f"external {ALIKE[1]}(amount: UInt)").replace(
        "    send(to, amount)\n", "")
    # No method has the name that the contract asks for, and `receive any()` answers.
    anyhow = texts["PaidOwn.hence"].replace("PaidOwn", "Anyhow").replace("  state given", "  interface Door { knock() }\n  endpoint Me using Door\n  state given").replace(
        "take(to: address, amount: UInt)", "take(to: Me)").replace("send(to, amount) during (receive)", "call to.knock() during (receive)").replace("receive()", "receive any()")
    write(root, texts | {"Alike.hence": alike, "Anyhow.hence": anyhow, "theorems/All.lean": "import Hence.Theory\nopen Hence.Core Spec\n"
        + "".join(f'hence_import {x} from "../{x}.hence"\n' for x in (*names, "Alike", "Anyhow"))
        + "theorem alike (h : Life Alike.spec) (_ : h.calls.length = 1) : h.now.given = h.now.given := rfl\n"
        + "theorem anyhow (h : Life Anyhow.spec) (_ : h.calls.length = 1) : h.now.given = h.now.given := rfl\n"
        + "example : neverItself OwnDoor.spec = true ∧ neverItself PaidOwn.spec = false ∧ neverItself Anyhow.spec = false := by native_decide\n"
        + "theorem never_given (h : Life EtherOwn.spec) (G : Group) (_ : h.others G = []) : h.now.given = 0 := by sorry\n"
        + "theorem keeps_coins : NoArbitrage Renamed coin := by sorry\n"
        + "theorem by_methods : NoArbitrage Renamed coin using take, save := by sorry\n"
        + "theorem others_only (h : Life OwnDoor.spec) : ∀ e ∈ h.entries, e.ctx.sender ≠ h.me := h.never_itself (by native_decide)\n"
        + "theorem wei (h : Life EtherOwn.spec) (G : Group) : h.gain G ether = h.gain G ether := rfl\n"
        + "theorem never (h : Life EtherOwn.spec) (G : Group) (_ : h.others G = []) : h.now.given = h.now.given := rfl\n"
        + "def Alone (h : Life EtherOwn.spec) (G : Group) : Prop := h.others G = []\n"
        + "theorem behind (h : Life EtherOwn.spec) (G : Group) (_ : Alone h G) : h.now.given = h.now.given := rfl\n"
        + "theorem outside (h : Life EtherOwn.spec) (G : Group) (_ : ∀ c ∈ h.entries, c.ctx.sender ∈ h.outside G) : h.now.given = h.now.given := rfl\n"
        + "theorem by_hand (h : Life EtherOwn.spec) (G : Group) (_ : ∀ c ∈ h.entries, c.ctx.sender ∈ G) : h.now.given = h.now.given := rfl\n"
        + "theorem sender (h : Life EtherOwn.spec) (a : Address) (_ : ∀ c ∈ h.calls, ∀ x ∈ c.inside, x.ctx.sender = a) : h.now.given = h.now.given := rfl\n"
        + "theorem count (h : Life EtherOwn.spec) (_ : h.calls.length = 1) : h.now.given = h.now.given := rfl\n"
        + "theorem renamed (h : Life Renamed.spec) (G : Group) (_ : h.others G = []) : h.now.coin = h.now.coin := rfl\n"
        # Without this premise it is false. With it no history has the call to `give`, although nobody but the contract makes one.
        + "theorem let_in (h : Life EtherOwn.spec) : h.now.given = 0 := by sorry\ntheorem uninterrupted (h : Life EtherOwn.spec) (_ : h.uninterrupted) : h.now.given = 0 := by sorry\n"
        + "theorem silent (h : Life EtherOwn.spec) : h.now.given = h.now.given := rfl\n"
        + "theorem paid (h : Life PaidOwn.spec) (_ : h.calls.length = 1) : h.now.given = h.now.given := rfl\n"
        + "theorem twin (h : Life OwnDoor.spec) (G : Group) (_ : h.others G = []) : h.now.coin = h.now.coin := rfl\n"
        # Nobody else calls with the contract's address, but the contract itself does when it calls itself.
        + "theorem self_too (h : Life EtherOwn.spec) : ∀ e ∈ h.entries, e.ctx.sender ≠ h.me := by sorry\n"})
    code, found, said = run(root, search=30)
    need(found, said)
    rows = {r["name"]: r for r in found["theorems"]}
    need(code == 3 and [rows[n]["status"] for n in ("never_given", "keeps_coins", "others_only")] == ["false", "false", "proved"], f"who can call itself: {said}")
    need([c["method"] for c in rows["never_given"]["counterexample"]["calls"]] == ["constructor", "take", "give"], f"the call to itself: {rows['never_given']}")
    need(rows["self_too"]["status"] == "false" and "give" in [c["method"] for c in rows["self_too"]["counterexample"]["calls"]], f"the contract as its own caller: {rows['self_too']}")
    need([rows[n]["status"] for n in ("let_in", "uninterrupted")] == ["false", "open"] and [x for x in rows["uninterrupted"]["granted"] if x.startswith(
        "nobody calls the contract while it waits for another contract to answer, not even the contract itself. ")], f"what an uninterrupted history leaves out: {rows['uninterrupted']}")
    says = {n: [(c["says"].partition(", because ")[0], *c["places"]) for c in r["conditions"] + r.get("afterwards", []) if "call itself" in c["says"]] for n, r in rows.items()}
    ether = [("EtherOwn does not call itself here", "take calls give, line 8")]
    need(says["paid"] == [("PaidOwn does not call itself here", "take calls receive, line 6")], f"a payment to itself: {says['paid']}")
    need(says["anyhow"] == [("Anyhow does not call itself here", "take calls knock, line 8")], f"a call that `receive any()` answers: {says['anyhow']}")
    need(says["alike"] == [("Alike does not call itself here", f"take calls {ALIKE[0]}, line 8")], f"another name with the same selector: {says['alike']}")
    need({n for n, x in says.items() if x} == {"outside", "by_hand", "sender", "count", "by_methods", "alike", "paid", "anyhow", "uninterrupted"} and all(x in ([], ether) for n, x in says.items() if n not in ("by_methods", "alike", "paid", "anyhow")), f"which statements a call to itself can escape: {says}")


def stops(root):
    """A true statement without a proof: the report shows a state that the invariants allow, and the call that breaks the statement from there."""
    source = "contract Fee {\n  state fee, planned: uint256\n\n  external plan(percent: UInt) {\n    require percent <= 100\n    planned = percent\n  }\n\n  external apply() { fee = planned }\n}\n"
    write(root, {"Fee.hence": source,
                 "theorems/Fee.lean": 'import Hence.Theory\nopen Hence.Core Spec\nhence_import Fee from "../Fee.hence"\n'
                                      "theorem at_most_100 : ∀ h : Life Fee.spec, h.now.fee ≤ 100 := by auto_hence\n"})
    code, found, said = run(root)
    row = found["theorems"][0]
    need(code == 3 and row["status"] == "open", f"a true statement is not refuted: {said}")
    step = row["search"].get("step", {})
    need(step.get("method") == "apply" and not step["reached"] and "planned = " in step["text"], f"the state that breaks the step: {said}")
    human = "\n".join(core_theorem.show([row], []))
    need("an induction over the calls stops at apply:" in human and "an invariant is missing that excludes it" in human, f"what the reader sees: {human}")
    # An interpreted search tries less, and its row says so.
    need(step and row["search"]["tactics"] == "compiled" and core_theorem.SLOW not in human, f"a compiled search: {human}")
    code, found, said = run(root, "--tactics", "interpreted")
    [slow] = found["theorems"]
    need(code == 3 and slow["search"]["tactics"] == "interpreted" and core_theorem.SLOW in "\n".join(core_theorem.show([slow], [])), f"an interpreted search: {said}")
    # With the invariant the statement is proved.
    write(root, {"Fee.hence": source.replace("uint256\n", "uint256\n  invariant planned <= 100\n", 1)})
    code, found, said = run(root)
    need(code == 0 and found["theorems"][0]["status"] in ("proved", "conditional"), f"the statement with its invariant: {said}")


BANK = """contract Bank {
  state x: uint256
  external g() { x = 2 }
}
"""
HELPER = """contract Helper {
  state x: uint256
  external f() { x = 1 }
}
"""


def named(root):
    """The name in `hence_import` picks the contract, wherever it stands in its file. Here a theorem holds for Helper and is false for Bank."""
    said_of = "theorem small{0} (h : Life {0}.spec) : h.now.x ≤ 1 := by auto_hence\n"
    head = "import Hence.Theory\nopen Hence.Core Spec\n"
    both = head + "".join(f'hence_import {x} from "../Two.hence"\n{said_of.format(x)}' for x in ("Bank", "Helper"))
    for order, text in ("Bank first", BANK + HELPER), ("Helper first", HELPER + BANK):
        at = write(root / order.split()[0], {"Two.hence": text, "theorems/T.lean": both})
        code, found, said = run(at)
        rows = {r["name"]: r for r in found["theorems"]}
        need(code == 3 and (rows["smallBank"]["status"], rows["smallHelper"]["status"]) == ("false", "proved"), f"{order}: which contract is taken: {said}")
        need([[x["contract"] for x in rows[f"small{x}"]["sources"]] for x in ("Bank", "Helper")] == [["Bank"], ["Helper"]] and "Bank creates" not in said, f"{order}: whom the report names: {said}")
        need("creates Bank" in rows["smallBank"]["counterexample"]["text"] and [x["contract"] for x in found["contracts"]] == ["Helper"], f"{order}: the history and the contracts: {said}")
    two = root / "Bank"
    # A name that the file does not have.
    write(two, {"theorems/T.lean": head + 'hence_import Real from "../Two.hence"\n' + said_of.format("Real")})
    code, found, said = run(two)
    need(code not in (0, 4) and "../Two.hence has no contract Real. It has Bank, Helper. To call one of them Real here, write for example: hence_import Bank as Real from" in said, f"an unknown name: {said}")
    # One that stands in a file behind it.
    write(two, {"Far.hence": 'import "Two.hence"\ncontract Far { state y: uint256 }\n', "theorems/T.lean": head + 'hence_import Bank from "../Far.hence"\n' + said_of.format("Bank")})
    code, found, said = run(two)
    need(code not in (0, 4) and "Bank stands in ../Two.hence, so import it from there" in said, f"a name of another file: {said}")
    # Another name in Lean. The report goes on with that of the source.
    write(two, {"theorems/T.lean": head + 'hence_import Bank as Helper from "../Two.hence"\n' + said_of.format("Helper")})
    code, found, said = run(two)
    [row] = found["theorems"]
    shown = "\n".join(core_theorem.show([row], found["contracts"]))
    need(code == 3 and row["status"] == "false" and row["sources"][0]["contract"] == "Bank" and "speaks about Bank (here Helper), " in shown and "creates Bank" in shown, f"a label: {shown}")
    # One label for two files. The theorem holds for the first contract and is false for the second one, so the report says neither.
    write(two, {"Nine.hence": BANK.replace("x = 2", "x = 9"), "theorems/T.lean": head + 'hence_import Bank from "../Two.hence"\nhence_import Bank from "../Nine.hence"\n'
                "theorem below (h : Life Bank.spec) : h.now.x ≤ 5 := by auto_hence\n"})
    code, found, said = run(two)
    [row], shown = found["theorems"], "\n".join(core_theorem.show(found["theorems"], found["errors"], found["contracts"]))
    need(code == 3 and [x["line"] for x in found["errors"]] == [4] and "Bank is already the name of another import" in found["errors"][0]["message"]
         and row["status"] == "error" and "below: there is an error outside of the theorems, so nothing is proved" in shown and "Nine.hence" not in shown.replace(found["errors"][0]["message"], ""), f"a label that is taken: {shown}")
    # Any other error outside of the theorems, in this file or in one that it imports. One inside of a theorem belongs to this theorem.
    fine = head + 'hence_import Bank from "../Two.hence"\ntheorem below (h : Life Bank.spec) : h.now.x ≤ 5 := by auto_hence\n'
    write(two, {"theorems/T.lean": fine + "def wrong : Nat := \"no\"\n", "theorems/After.lean": "import theorems.T\nopen Hence.Core Spec\ntheorem after (h : Life Bank.spec) : h.me = h.me := rfl\n"})
    code, found, said = run(two)
    need(code == 3 and {r["name"]: r["status"] for r in found["theorems"]} == {"below": "error", "after": "error"} and all("After an error a name can stand" in r["errors"][0]["message"] for r in found["theorems"]), f"an error outside of the theorems: {said}")
    write(two, {"theorems/T.lean": fine + "theorem unfinished (h : Life Bank.spec) : h.now.x ≤ 1 := by auto_hence\n"})
    code, found, said = run(two)
    need(code == 3 and {r["name"]: r["status"] for r in found["theorems"]} == {"below": "proved", "unfinished": "false", "after": "proved"}, f"a theorem that fails beside one that is proved: {said}")
    (two / "theorems/After.lean").unlink()
    # The package of the other contract, whatever the import calls the first one.
    write(two, {"theorems/T.lean": head + 'hence_import Bank as Helper from "../Two.hence"\ntheorem same (h : Life Helper.spec) : h.me = h.me := rfl\n'})
    of_helper = built(two / "Two.hence", root / "OfHelper")
    code, found, said = run(two, "--package", of_helper)
    need(code == 3 and found["reason"] == "source" and "it is a package of Helper, and no theorem speaks about Helper" in said, f"the package of the other contract: {said}")
    write(two, {"Bank.hence": BANK.replace("x = 2", "x = 1")})
    code, found, said = run(two, "--package", built(two / "Bank.hence", root / "OtherBank"))
    need(code == 3 and found["reason"] == "source" and "another text of Bank" in said, f"the package of another contract with this name: {said}")
    # Its own package, built from a file where it is the last one.
    write(two, {"Bank.hence": BANK})
    code, found, said = run(two, "--package", built(two / "Bank.hence", root / "OfBank"))
    need(code == 0 and found["theorems"][0]["packages"][0]["holds"] and found["theorems"][0]["packages"][0]["contract"] == "Bank", f"its own package: {said}")


def deployed(root):
    """What `packages` says needs a project with proved, false and open theorems."""
    honest(root)
    packages(root)


def main():
    parts = dict(honest=honest, complete=complete, library=library, empty=empty, unclear=unclear, unlocked=unlocked, arrivals=arrivals, joined=joined, apart=apart, ready=ready, small=small, late=late, functions=functions, forged=forged, silent=silent, named=named, disguised=disguised, unreadable=unreadable, missing=missing, together=together, waiting=waiting, waits=waits, aims=aims, answers=answers, narrow=narrow, itself=itself, gifts=gifts, brought=brought, conditions=conditions, constructors=constructors, blanks=blanks, versions=versions, stops=stops, unseen=unseen, words=words, forms=forms, families=families, window=window, packages=deployed, seeming=seeming, parts=parts_of_a_table)
    if unknown := [x for x in sys.argv[1:] if x not in parts]:
        raise SystemExit(f"no part {', '.join(unknown)}. There are {', '.join(parts)}")
    # `packages` starts with `honest`, which is not run twice.
    chosen = sys.argv[1:] or [x for x in parts if x != "honest"]
    core.core_solvers.find()
    reading()
    (ROOT / ".work").mkdir(exist_ok=True)
    with TemporaryDirectory(dir=ROOT / ".work", prefix="theorem-") as tmp:
        for name in chosen:
            # What a run keeps does not go into the cache of the user.
            os.environ["XDG_CACHE_HOME"] = str(Path(tmp) / "cache" / name)
            parts[name](Path(tmp) / name)
            print(f"{name}: passed", flush=True)
    print("Theorems about specifications passed.")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Check theorems in Lean about specifications. No bytecode takes part, unless a package is given.

Usage: scripts/core_theorem.py [--json] [--package PACKAGE]... [PROJECT | FILE.lean]...

A project is a folder:

  Pool.hence              the specification, or several
  theorems/*.lean         each theorem in these files is a result and has a row in the report
  lemmas/*.lean           what the theorems import

Each file imports Hence.Theory, and others by their place, as in `import lemmas.Rounding`. A source is named by its path from
the folder of the file: `hence_import Pool from "../Pool.hence"`. A theorem about every history of the contract begins with
`(h : Life Pool.spec)`. A single file works too. Then the project is its folder, or the one above `theorems`.

Two programs take part. Lean compiles the files, each one again only if it, something that it imports or the engine
has changed. Then scripts/core_theorem.lean checks the result, which is not the run that made it. It takes only the
declarations from the files: the kernel checks all of them again, functions are compiled and evaluated again, and the
solvers answer again. So nothing that a file says about itself makes a theorem count.

For a theorem without a proof a third one runs the specification and looks for a history that breaks the statement. It counts
only as a theorem that says the opposite, which is checked like all others. If nothing is found the theorem stays open.

Lean runs code of the files while it compiles them, with the rights of the user. So a project of somebody else is a
program: read it first, or check it on a machine with nothing to lose.

With --package the package is verified too, and each theorem that begins with a life of its specification is
stated for the deployed contract.

A theorem about histories is silent about a call that would break an invariant of the source, since the specification gives no
result to it. So for each contract the engine has to show, from the source alone, that its histories leave no call out. That is a
theorem of Lean too (`Sure`), and it is checked like those of the user. A package shows it for its bytecode, so a theorem that
holds for a package does not need this.

What Lean compiles of a project stays in the cache of the user, ~/.cache/hence/theorems/, and never in the project: a file
that came with it need not belong to its text.

A theorem has one of these results:

  proved
  conditional   proved, but it says what it seems to say only under the listed conditions. One of them is that some history meets the
                premises, if the search has found none
  false         a history breaks it
  open          neither, also if it rests on an axiom ("assumed")
  error         the statement has an error, a call breaks an invariant of the source, or it is shown that the theorem says nothing:
                nobody can create the contract, or no history meets the premises

The whole run has a limit in time, --minutes. What is not done by then is open, or a condition of a theorem that is proved, and what is
done is kept for the next run. A file of Lean leaves a third of the time for the others, and an entry of a contract half of it.

The exit code is 0 if every theorem is proved, 4 if some are only proved under conditions, 3 if there is anything worse or one
does not hold for a package, and 1 for any other failure. --accept NAME takes the conditions of one theorem. Then the
exit code is 0 if nothing else is wrong, and the status of the whole report is "accepted" instead of "proved".
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed, wait
from contextlib import contextmanager
import fcntl
import json
import math
import os
from pathlib import Path
import re
import sys
import unicodedata
from tempfile import TemporaryDirectory
import threading
from types import SimpleNamespace
from time import monotonic, sleep

import core
import core_property

ABOUT = """Check theorems in Lean about specifications.

  PROJECT/Pool.hence        the specification, or several
  PROJECT/theorems/*.lean   each theorem in these files is a result
  PROJECT/lemmas/*.lean     what the theorems import

Each file imports Hence.Theory, and reads a source with a path from its own folder: hence_import Pool from "../Pool.hence"
A theorem about every history of the contract begins with (h : Life Pool.spec).

A theorem is proved, proved under conditions, false with a history that breaks it, or open. Or there is an error, in its statement
or in the source. With --package the package is verified too, and the theorems about its specification are stated for the deployed
contract. Exit code 0 means that all of them are proved, 4 that some are proved under conditions only, 3 that one is false or open,
rests on an axiom or has an error, and anything else is a failure of the command.
"""
PROJECT = "Hence.Core.Theory.Project"
SEARCH = "Hence.Core.Theory.Refuted"
KEPT = "Hence.Core.Theory.Kept"
ROOTS = "Hence.Theory", PROJECT, SEARCH, KEPT, "Hence.Core.Theory.Audit"
RESULTS = "theorems"
KEEP = "theorems"   # in the cache of the user
TAKEN = "Hence", "Lean", "Init", "Std", "Lake"   # a file of the project never stands for one of these
TOGETHER = "about the specifications only: it speaks about several contracts in one history, and that deployed contracts have such a history is not proved"
CERTIFICATE = "hence_certificate"   # the module of a package, which no file of a user can import
ALONE = ("This is about the specification only. It says something about a contract once its package is verified too, so give the package with "
         "--package.")
UNBOUND = "The package supplied does not establish these results for deployed code. They apply only to the specifications."
DEPLOYED = ("For the bytecode, a life in these theorems is what has happened to a contract with this creation code: its creation and its calls, "
            "without those that failed or that a caller has undone. A call that came in while the contract was waiting for another one stands "
            "inside the call that was waiting. Callers, payments, block times, arguments, results, events, the answers of other contracts and "
            "the state after each call are the same. Only static calls can be missing among those inside. This holds as long as no two inputs "
            "that are hashed have the same Keccak hash.")

ASSUMED = ("What a contract assumes about the answers of others is not proved. The theorem covers the time before the first transaction in which an "
           "answer breaks it.")


class Unusable(Exception):
    """The project cannot be read as asked. Nothing is said about a theorem."""


def comment(text, at):
    """The end of the block comment that begins here. Lean nests them."""
    depth = 0
    for m in re.compile(r"/-|-/").finditer(text, at):
        depth += 1 if m[0] == "/-" else -1
        if depth == 0:
            return m.end()
    return len(text)


def blank(text, at=0):
    """The first place from here on that is neither space nor comment."""
    while True:
        at = re.compile(r"\s*").match(text, at).end()
        if text.startswith("--", at):
            at = (text.find("\n", at) + 1) or len(text)
        elif text.startswith("/-", at):
            at = comment(text, at)
        else:
            return at


def imports(text):
    found, at = [], 0
    while m := re.compile(r"(?:module|prelude)\b|(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)").match(text, at := blank(text, at)):
        found += [m[1].replace("«", "").replace("»", "")] if m[1] else []
        at = m.end()
    return found


def ending(text, object_):
    """The file with the command that writes the result. It needs an import, which goes into a line that is there, so that each
    line keeps its number."""
    at = blank(text)
    if m := re.compile(r"(?:module|prelude)\b").match(text, at):
        at = blank(text, m.end())
    elif not imports(text):
        # A comment for the next declaration belongs to it, so nothing can stand between the two.
        at = 0
    return f"{text[:at]}import {PROJECT} {text[at:]}\nhence_compiled {core.quote(str(object_))}\n"


# The commands of the engine that make theorems. A command of the user can have a similar name.
ENGINE = ["compiled", "duties", "empty", "import", "invariants", "keeps", "meets", "refute", "sure", "together"]
PART = r"(?:def|abbrev|structure|inductive|class|instance|mutual|refute|hence_(?:" + "|".join(ENGINE) + r"))\b"


def written(text, line, column):
    """What stands in the file where Lean has made a theorem: "theorem", "part" for a definition or a command of the engine, which make theorems
    of their own, or "command" for anything else, such as a macro of the user."""
    at = blank(text, sum(len(x) + 1 for x in text.split("\n")[:line-1]) + column)
    while text.startswith("@[", at):
        depth = 0
        for m in re.compile(r"[\[\]]").finditer(text, at):
            depth += 1 if m[0] == "[" else -1
            if depth == 0:
                at = blank(text, m.end())
                break
        else:
            return "command"
    begins = re.compile(r"(?:(?:private|protected|public|local|scoped|noncomputable|partial|unsafe|nonrec)\s+)*(?:(theorem|lemma)\b|" + PART + ")").match(text, at)
    if begins:
        return "theorem" if begins[1] else "part"
    # A field of a structure that is a statement is a theorem for Lean. It stands inside of the command.
    lines = text.splitlines()
    first = lines[command(lines, line)[0] - 1] if line <= len(lines) else ""
    return "part" if re.match(r"(?:@\[[^\]]*\]\s*)*(?:\w+\s+)*?" + PART, first) else "command"


class Module:
    def __init__(self, project, name, path):
        self.project, self.name, self.path = project, name, path
        try:
            self.text = path.read_text()
        except UnicodeDecodeError as exc:
            raise Unusable(f"{shown(path)} is not a text in UTF-8") from exc
        self.imports = imports(self.text)
        self.key = self.messages = None
        self.late = None    # why nothing is known about this file, if the limit in time came before its end
        self.at = ""        # what Lean was working on then

    def place(self, folder, ending):
        return self.project.keep / folder / (self.name.replace(".", "/") + ending)


def visible(text):
    """Whatever a terminal would obey instead of showing it, for example a sign that erases a line or turns the direction of the text."""
    return re.sub(r"[^ -~]", lambda m: f"\\u{{{ord(m[0]):x}}}" if unicodedata.category(m[0]) in ("Cc", "Cf", "Zl", "Zp", "Cs") else m[0], text.replace("\t", "    "))


def say(text, file=None):
    """The only way to the screen, so that no text from the files gets there as it is."""
    print("\n".join(map(visible, text.split("\n"))), file=file or sys.stdout, flush=True)


def as_json(x, **options):
    """The same values as ever. Signs that a terminal would obey are written as JSON has them."""
    return re.sub(r"[^ -~\n]", lambda m: m[0] if visible(m[0]) == m[0] else json.dumps(m[0])[1:-1], json.dumps(x, ensure_ascii=False, **options))


def shown(path):
    """As seen from the folder where the user is, unless that is longer."""
    return min(os.path.relpath(path), str(path), key=len)


def kept(root):
    """Where this user keeps what Lean has compiled of the project in this folder."""
    folder, _ = core.core_solvers.cache()
    folder.mkdir(parents=True, exist_ok=True, mode=0o700)
    if not core.core_solvers.cache()[1]:
        raise Unusable(f"use a private XDG_CACHE_HOME. Others can write into {folder}")
    return folder / KEEP / core.digest(str(root).encode())[:16]


class Project:
    def __init__(self, root, files):
        self.root, self.keep = root, kept(root)
        self.modules = {}
        self.results = [self.module(self.name(x)) for x in files]
        self.order = []
        for x in self.results:
            self.visit(x, [])

    def name(self, path):
        parts = path.relative_to(self.root).with_suffix("").parts
        for x in parts:
            if not re.fullmatch(r"[^\W\d]\w*", x):
                raise Unusable(f"{shown(path)}: rename it. {x} is no name in Lean, which has letters, digits and _, and no digit in front")
        if parts[0] in TAKEN:
            raise Unusable(f"{shown(path)}: rename it. {parts[0]} is a name of the engine or of Lean")
        return ".".join(parts)

    def module(self, name):
        """The file of the user with this name, or None if there is none."""
        if name not in self.modules:
            path = self.root / (name.replace(".", "/") + ".lean")
            usable = re.fullmatch(r"\w+(\.\w+)*", name) and name.split(".")[0] not in TAKEN
            self.modules[name] = Module(self, name, path) if usable and path.is_file() else None
        return self.modules[name]

    def visit(self, x, above):
        """Everything that a file imports comes before it."""
        if x in above:
            raise Unusable(f"{shown(x.path)} imports itself" + "".join(f", by {shown(y.path)}" for y in above[above.index(x)+1:]))
        if x in self.order:
            return
        for name in x.imports:
            if y := self.module(name):
                self.visit(y, [*above, x])
            elif not (core.ROOT / (name.replace(".", "/") + ".lean")).is_file() and name.split(".")[0] not in ("Lean", "Init", "Std"):
                raise Unusable(f"{shown(x.path)} imports {name}, and there is no {name.replace('.', '/')}.lean in {shown(self.root)}. "
                               "Otherwise only the engine and the library of Lean can be imported")
        self.order.append(x)


def find(given):
    """One project for each place that the user names."""
    found = {}
    for path in given:
        path = path.resolve()
        if path.is_dir():
            root, files = path, sorted((path / RESULTS).rglob("*.lean")) if (path / RESULTS).is_dir() else []
            if not files:
                raise Unusable(f"there is no file {RESULTS}/*.lean in {shown(path)}")
        elif path.suffix != ".lean":
            raise Unusable(f"{shown(path)} is not a file of Lean. The theorems stand in {RESULTS}/*.lean, and they name the specification")
        else:
            above = next((x for x in path.parents if x.name == RESULTS), None)
            root, files = above.parent if above else path.parent, [path]
        found.setdefault(root, []).extend(x for x in files if x not in found.get(root, []))
    return [Project(root, files) for root, files in found.items()]


minutes = 10        # what --minutes says
GRACE = 60          # seconds after the limit for the check of what is done
running = {}        # what the command is doing: since when, and a function that says how far it is


def listed(words):
    return " and ".join([", ".join(words[:-1]), words[-1]] if len(words) > 1 else words)


def the_limit():
    return f"the limit of {minutes:g} minute{'s'[:minutes != 1]}"


@contextmanager
def grace():
    """For short steps, which can begin after the limit. Without them the report could not say what is done."""
    core.deadline += GRACE
    try:
        yield
    finally:
        core.deadline -= GRACE


@contextmanager
def step(what, at=lambda: ""):
    """A part of the work. The screen shows it while it runs, and at its end how long it took, unless it was short."""
    key, began = object(), monotonic()
    running[key] = what, began, at
    how = ""
    try:
        yield
    except core.core_stop.Late:
        how = ", stopped at the limit"
        raise
    finally:
        del running[key]
        if how or monotonic() - began >= 10:
            say(f"{what}: {monotonic() - began:.0f} s{how}", sys.stderr)


@contextmanager
def watched(every=30):
    """Says once in EVERY seconds what the command is doing."""
    stop, began = threading.Event(), monotonic()

    def watch():
        while not stop.wait(every):
            now = monotonic()
            for what, since, at in sorted(running.copy().values(), key=lambda x: x[1])[:4]:
                say(f"{int(now - began) // 60}:{int(now - began) % 60:02} {what}, {now - since:.0f} s so far{': ' * bool(x := at())}{x}", sys.stderr)
    thread = threading.Thread(target=watch, daemon=True)
    thread.start()
    try:
        yield
    finally:
        stop.set()
        thread.join()


def last_line(file):
    """What a run of Lean is working on: the last line that it has written there."""
    lines_ = file.read_text(errors="replace").splitlines() if file.exists() else []
    return lines_[-1] if lines_ else ""


@contextmanager
def alone(project):
    """Two runs at the same time would write the same files."""
    project.keep.mkdir(parents=True, exist_ok=True)
    with open(project.keep / "lock", "w") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            say(f"another run checks {shown(project.root)}, waiting for it", sys.stderr)
            while True:
                try:
                    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    break
                except BlockingIOError:
                    if monotonic() >= core.deadline:
                        raise RuntimeError(f"another run still checks {shown(project.root)}") from None
                    sleep(0.2)
        yield


def engine(names):
    """What these modules of the engine are, with everything below them. Lake has written it down."""
    found = []
    for name in sorted({*ROOTS, *names}):
        trace = core.LIBRARY / (name.replace(".", "/") + ".trace")
        found.append(json.loads(trace.read_text())["depHash"] if trace.is_file() else name)
    return core.digest(" ".join(map(str, found)).encode())


def read(messages):
    """What `Theory.source` in Hence/Core/Theory/Project.lean says about each source."""
    return [json.loads(m["data"].removeprefix("hence-source ")) for m in messages if m["data"].startswith("hence-source ")]


def sources(x, messages):
    """The files behind the specifications of this file, with what is in them now. Their paths count from its folder. Nobody
    knows them after an import that has failed, so then the result is not used again."""
    if sum(m["data"].startswith("hence-import ") for m in messages) != len(read(messages)):
        return None
    folder = x.path.parent
    names = {name for row in read(messages) for name in row["files"]}
    return {name: core.digest((folder / name).read_bytes()) if (folder / name).is_file() else None for name in sorted(names)}


def messages_of(out):
    """The messages of Lean. A file can print other lines, and a killed Lean stops in the middle of one."""
    found = []
    for line in out.splitlines():
        try:
            m = json.loads(line)
        except ValueError:
            continue
        if isinstance(m, dict) and {"data", "severity", "pos"} <= m.keys():
            found.append(m)
    return found


def line_places(project, x):
    """Where a line of the source of a contract stands, in words. Lean counts the lines of a source with everything that it imports as one text."""
    rows = [json.loads(m["data"].removeprefix("hence-lines ")) for y in [x, *project.order] for m in y.messages if m["data"].startswith("hence-lines ")]
    parts = {}
    for r in rows:
        parts.setdefault(r["contract"], r["parts"])

    def place(contract, line, always=False):
        files, rest = parts.get(contract, []), line
        for file, count in files if len(files) > (0 if always else 1) else ():
            if rest <= count:
                return f"{file}, line {rest}"
            rest -= count
        return f"line {line}"
    return place


def lines(project, x, contract):
    """The same for one contract."""
    place = line_places(project, x)
    return lambda line: place(contract, line)


def told(place, found, contract):
    """The text of a history with these places. In a history of several contracts each has a name: "creates pool = ThreePool(…)"
    and "calls pool.swap(…)". There every line names its file."""
    names = dict(re.findall(r"^ *\S+ creates (\w+) = (\w+)\(", found, flags=re.M))

    def one(text):
        end = re.search(r"(?<=\()line (\d+)(?=\)$)", text)
        if not end:
            return text
        name = re.search(r" creates (?:\w+ = )?(\w+)\(| calls (\w+)\.", text) if names else None
        whose = (name[1] or names.get(name[2])) if name else contract
        return f"{text[:end.start()]}{place(whose, int(end[1]), bool(names))})"
    return "\n".join(one(x) for x in found.split("\n"))


def compiled(project, x, among=1, until=None):
    """Compile a file, or take what is there if nothing has changed."""
    below = [project.module(n) for n in x.imports]
    key = core.digest(json.dumps([engine(n for n, y in zip(x.imports, below) if y is None), x.text, [y.key for y in below if y]]).encode())
    object_, record, copy = x.place("lean", ".olean"), x.place("said", ".json"), x.place("text", ".lean")
    try:
        old = json.loads(record.read_text())
        fresh = old["key"] == key and object_.is_file() and core.digest(object_.read_bytes()) == old["olean"] and old["sources"] is not None and sources(x, old["messages"]) == old["sources"]
    except (OSError, ValueError, KeyError):
        fresh = False
    if not fresh:
        for y in (object_, record, copy):
            y.parent.mkdir(parents=True, exist_ok=True)
        record.unlink(missing_ok=True)
        object_.unlink(missing_ok=True)
        copy.write_text(ending(x.text, object_))
        progress = x.place("said", ".progress")
        progress.unlink(missing_ok=True)
        with step(shown(x.path), lambda: last_line(progress)):
            out, err, code, short = core.bounded("--json", f"--root={project.keep / 'text'}", f"-Dweak.hence.folder={x.path.parent}",
                                                 f"-Dweak.hence.auto.progress={progress}", copy, folders=[project.keep / "lean"], among=among, until=until)
        messages = messages_of(out)
        if short:
            raise RuntimeError(f"{shown(x.path)}: {short}")
        if code not in (0, 1):
            raise RuntimeError(f"{shown(x.path)}: Lean ended with exit code {code}. {err.strip()[-1000:]}")
        old = {"key": key, "messages": messages, "sources": sources(x, messages), "olean": core.digest(object_.read_bytes()) if object_.is_file() else None}
        record.write_text(json.dumps(old))
    x.messages = old["messages"]
    # A file that imports this one depends on what it proves, and that on the sources that it has read.
    x.key = core.digest(json.dumps([key, old["sources"]]).encode())
    if old["olean"] is None:
        faults = problems(x) or [dict(line=None, message="Lean has not reached the end of the file")]
        raise core.Rejected("source", "\n".join(f"{shown(x.path)}{', line ' + str(p['line']) if p['line'] else ''}: {p['message']}" for p in faults))


def problems(x):
    """The errors of a file, each with its line. Whoever misses the name of a field sees the names that there are."""
    last = x.text.count("\n") + 1
    states = {name: fields for m in x.messages if m["data"].startswith("hence-names ") and m["pos"]["line"] > last
              for name, fields in json.loads(m["data"].removeprefix("hence-names ")).items()}

    def said(text):
        at = re.search(r"^Invalid field .*?does not contain `([\w.]+)\.", text)
        return text + (f"\n{at[1].removeprefix('Hence.Core.Spec.')} has these fields: {', '.join(states[at[1]])}" if at and at[1] in states else "")
    found = [dict(line=min(m["pos"]["line"], last), message=said(core.plain(m["data"]))) | ({"mistaken": True} if m.get("kind") == "hence.truth" else {})
             for m in x.messages if m["severity"] == "error"]
    return [p for i, p in enumerate(found) if p not in found[:i]]


DECLARES = re.compile(r"(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|noncomputable|partial|unsafe|nonrec)\s+)*(?:def|abbrev|structure|inductive|class|theorem|lemma|hence_together)\s+([^\s:({\[]+)")


def command(text, line):
    """The command around a line of a file, as its first and its last line. Whatever begins at the margin is a new one."""
    begins = [i for i, x in enumerate(text, 1) if re.match(r"[^\W\d]|[@#/]", x)]
    return max((i for i in begins if i <= line), default=1), next((i - 1 for i in begins if i > line), len(text))


def all_problems(project):
    """The errors of all files. If a source could not be read, its names are missing, and so are those of all that is defined with them.
    What is wrong with a command that uses one of them has `follows`: what could not be read, and where. The user can only repair that."""
    found, missing = [], {}
    for x in project.order:
        lost = {name: at for n in x.imports if (y := project.module(n)) for name, at in missing[y.name].items()}
        wrong, text = problems(x), x.text.splitlines()
        failed = {m["pos"]["line"]: m["pos"]["column"] for m in x.messages if m["data"].startswith("hence-import ")}
        for p in wrong:
            if p["line"] in failed:
                name = re.compile(r"[\w.]+").match(text[p["line"] - 1], failed[p["line"]])
                lost |= {name[0]: (name[0], x, p["line"])} if name else {}
            else:
                first, last = command(text, p["line"])
                about = "\n".join(text[first - 1:last])
                if cause := next((at for name, at in lost.items() if re.search(rf"(?<![\w.]){re.escape(name)}(?!\w)", about)), None):
                    p["follows"] = cause
                    if name := DECLARES.match(about):
                        lost.setdefault(name[1], cause)
            found.append(dict(module=x.name, file=shown(x.path), **p))
        missing[x.name] = lost
    return found


def declared(text):
    """The theorems in a file that Lean has not finished, each with its name and its line."""
    found, inside, at = [], [], 0
    while (at := blank(text, at)) < len(text):
        if m := re.compile(r"(namespace|(?:noncomputable\s+)?section|mutual|end)\b[ \t]*(\S*)").match(text, at):
            if m[1] == "end":
                del inside[-1:]
            else:
                inside.append(m[2] if m[1] == "namespace" else "")
        elif m := re.compile(r"(?:(?:open|set_option)\b[^\n]*?\bin\s+)*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|noncomputable|unsafe|nonrec)\s+)*(?:theorem|lemma)\s+([^\s:({\[]+)").match(text, at):
            found.append((".".join(filter(None, [*inside, m[1]])), text.count("\n", 0, m.start(1)) + 1))
        at = text.find("\n", m.end() if m else at) + 1 or len(text)
    return found


def bare(x, name, line, **more):
    """The row of a theorem that Lean does not know."""
    return dict(name=name, file=shown(x.path), line=line, status="open", together=False, doc=None, statement="", about=[], errors=[], uses=[], waits=[], ready=None, granted=[], keeps=[],
                axioms=[], native=[], solvers=[], packages=[], broken=[], conditions=[], accepted=False, sources=[], beside=[], search={}) | more


def undecided(x):
    """A row for each theorem in a file that Lean has not finished. Nothing is known about them, also of those that stand in front."""
    working, _, part = x.at.partition(": ")
    for name, line in declared(x.text):
        why = f"auto_hence was working on {part}" if name == working and part != "done" else x.late
        yield bare(x, name, line, late=f"not decided within {the_limit()}: {why}")


def compile_all(project, jobs):
    """The files in their order, and those that do not need each other at the same time. One that takes long leaves a third of the time for
    what the report says about the others."""
    done, failed = {}, []
    end = core.deadline - 20 * minutes * (len(project.order) > 1)

    slots = threading.Semaphore(jobs)

    def one(x):
        wait([done[y] for n in x.imports if (y := project.module(n))])
        with slots:
            if not failed:
                try:
                    if below := next((y for n in x.imports if (y := project.module(n)) and y.late), None):
                        x.late, x.messages = f"{shown(below.path)}, which it imports, was not finished", []
                    else:
                        compiled(project, x, min(jobs, abreast(project)), end)
                except core.core_stop.Late:
                    x.late, x.at, x.messages = "Lean did not reach the end of its file", last_line(x.place("said", ".progress")), []
                except BaseException as exc:
                    failed.append(exc)
    with ThreadPoolExecutor(len(project.order)) as pool:
        for x in project.order:
            done[x] = pool.submit(one, x)
    if failed:
        raise failed[0]


def received(packages, known):
    """The families of the packages about which there are theorems. Another package can only belong to one of them."""
    specs = {}
    for path in packages:
        try:
            core.read(path)
            specs[path] = json.loads(core.specification(path.resolve() / "source.hence"))
            if any(specs[path]["name"] == x["name"] for at, x in specs.items() if at != path):
                raise core.Rejected("source", f"two packages are named {specs[path]['name']}")
        except core.Rejected as exc:
            raise core_property.of(exc, path) from exc
    names, families = {x["name"]: path for path, x in specs.items()}, {}
    for path, spec in specs.items():
        if any(x["name"] == spec["name"] for x in known.values()):
            families[path] = family(path, spec, known, names)
    used = {name for x in families.values() for name in x}
    for path, spec in specs.items():
        if spec["name"] not in used:
            raise core_property.of(core.Rejected("source", f"it is a package of {spec['name']}, and no theorem speaks about {spec['name']}"), path)
    return [(path, specs[path], x) for path, x in families.items()]


def family(path, spec, known, names):
    """The contract of a package, and all that it creates and relies on."""
    try:
        if spec not in known.values():
            mine = next(x for x in known.values() if x["name"] == spec["name"])
            other = "another text" if core.bare(mine) != core.bare(spec) else "a text with other line numbers"
            raise core.Rejected("source", f"the package was built from {other} of {spec['name']} than the one that the theorems import. "
                                "Import the source of the package, or build the package again from yours")
        main = core.member(path / "source.hence", path)
        if main.version or main.replaces:
            raise core.Rejected("unsupported", f"the code of {spec['name']} can be replaced. A theorem cannot be stated yet for the package of such a contract")
        return core.related(main, path, others=names)
    except core.Rejected as exc:
        raise core_property.of(exc, path) from exc


def package(folder, path, spec, family, limit, clock):
    """Verify a package and leave its certificate as a module in this folder. No file of the user takes part in this. The audit
    relies on the certificate, so it is made in every run: one that lies in the project could come from anybody."""
    main, *others = family.values()
    about = core.certificate(main, others, limit, False, clock)
    module = f"{CERTIFICATE}_{core.digest(about.encode())[:16]}"
    object_, copy = folder / f"{module}.olean", folder / f"{module}.lean"
    copy.write_text(about)
    say(f"verifying the package {shown(path)}", sys.stderr)
    progress = folder / f"{module}.progress"

    def busy():
        parts, ended = core.pending(progress.read_text(errors="replace") if progress.exists() else "")
        return f"{ended} parts ended" + (f", busy with {core.TASK.match(next(iter(parts)))[1]}" if parts else "")
    try:
        with step(f"verifying the package {shown(path)}", busy):
            out, err, code, short = core.bounded("--json", f"--root={folder}", "-o", object_, f"-Dweak.hence.core.progress={progress}", copy)
    except core.core_stop.Late:
        # A theorem can only be stated for a package that is verified completely.
        return None, {"late": f"its certificate was not checked within {the_limit()}"}
    if short:
        raise RuntimeError(short)
    messages = [json.loads(line) for line in out.splitlines()]
    found = [json.loads(m["data"].removeprefix("hence-open ")) for m in messages if m["data"].startswith("hence-open ")]
    if found:
        rejected = core.opened(found, main.hints, main.source)
        core.undated(rejected.open, spec, clock)
        raise core_property.of(rejected, path)
    report = next((json.loads(m["data"].removeprefix("hence-report ")) for m in messages if m["data"].startswith("hence-report ")), None)
    failures = [core.plain(m["data"]) for m in messages if m["severity"] == "error"]
    if code or failures or report is None or not object_.is_file():
        raise RuntimeError("the certificate failed for no stated reason\n" + "\n".join(failures or [out, err]))
    core.agreed(report, family, limit, clock)
    callees, deployment = core.surrounded(report, family)
    premises = [{k: x[k] for k in ("contract", "assumption", "method", "condition")} for x in report["premises"]]
    return module, {"creationSha256": core.digest(main.creation), "runtimeSha256": core.digest(main.runtime), "blockGasLimit": limit, "clock": clock,
              "callees": callees, "deployment": deployment, "premises": premises} | core.engraving(family) | {x: report[x] for x in ("axioms", "native", "solvers")}


UNCLEAR = "its statement has an error"
NOT_MET = "some history with a call meets its premises. None was found, and if there is none the theorem says nothing about the contract"
NOT_KNOWN = "some history meets its premises. If there is none, the theorem says nothing about the contract. This is not known"
NOT_CREATED = "somebody can create {}. No creation was found, and if there is none the theorem says nothing about any contract"
# What was shown about a theorem without an example. It is true and useless.
EMPTY = {"contracts": "nobody can create {}, so it says nothing", "premises": "no history meets its premises, so it says nothing"}
# What `h.gain` can miss: the condition, why it is needed, how each place in the source reads, and what helps. A new kind of `Gap` in
# Hence/Core/Theory/Counted.lean needs its line here. `what` is a method with its token, and `within` the method of the contract with the place.
COUNTS = "If the source of the token is known, use h.balanceChange, which counts every change of a balance"
ERC20 = {"transfer": "transfer(address,uint256) returns (bool)", "transferFrom": "transferFrom(address,address,uint256) returns (bool)"}
FORM = "Its declaration is not that of ERC-20, which is {standard}"
GAPS = {
    "mint": ("none of the {units} that are minted here goes to the group", "h.gain does not count that", "{within} calls {what}", COUNTS),
    "burn": ("none of the {units} that are burned here is taken from the group", "h.gain does not count that", "{within} calls {what}", COUNTS),
    "call": ("the group gets and loses nothing through {what}", "h.gain counts transfer and transferFrom only", "{within} calls it", None),
    "other token": ("{token} and {field} are different contracts", "h.gain does not count these calls", "{within} calls {what}",
                    "The source shows it with an invariant {token} != {field}, if only the constructor sets the two"),
    # The next four have the name of a transfer. `h.gain` goes by the name and the number of the arguments.
    "uncounted form": ("the group gets and loses nothing through {what}", "h.gain does not count it. " + FORM, "{within} calls {declared}", None),
    "other form": ("{what} moves what {method} of ERC-20 moves with these arguments", "h.gain counts that. " + FORM, "{within} calls {declared}", None),
    "view": ("{what} moves what {method} of ERC-20 moves with these arguments", "h.gain counts that. " + FORM, "{within} calls {declared}",
             "A view moves nothing, so this holds only for an amount of 0. If the method pays, declare it without view"),
    "number": ("the last argument of {what} is an amount and not the number of an NFT", "h.gain counts it as an amount. " + FORM, "{within} calls {declared}", None),
    "changes": ("{token} is the same token in the whole history", "h.gain looks at one token", "{within} writes it", None),
    "chosen": ("the statement means the same token in the whole history, also if {token} changes", "h.gain looks at one token", "{within} writes it", None),
    "offers": ("{token} is not {contract} itself", "h.gain does not count what its own methods move", "{method}", None),
}
NOT_KEPT = "A theorem about histories says nothing about a call that breaks an invariant"


def unknown(rows, texts):
    """A condition if a statement names a method or a field that none of these sources has. A premise about such calls is always
    true, or never, and the theorem then says less than it seems to."""
    names = {x for row in rows for x in row["names"]}
    if not (missing := [x for x in texts if x not in names]):
        return None
    return (f"the statement means what it says. It names {', '.join(map(core.quote, missing))}, and no contract here has a method, field, event or error of this name. " +
            ". ".join(dict.fromkeys(f"{row['names'][0]} has the methods {', '.join(dict.fromkeys(row['methods']))}" for row in rows if row["methods"])))


def form(x):
    """How `h.gain` takes a call with the name of a transfer and another declaration."""
    if not x["read"]:
        return "uncounted form"
    return "view" if x["view"] else "number" if x["declared"] == "transferFrom(address,address,uint256)" else "other form"


def unseen(project, r):
    """What `h.gain` can miss at the tokens of the statement, as conditions with their places. The rows are those of `gaps` in Counted.lean."""
    found, place, many = {}, line_places(project, project.modules[r["module"]]), len(r["about"]) > 1
    for x in r["gaps"]:
        kind, token, field, method = (x[k] for k in ("kind", "token", "field", "method"))
        if kind == "me":
            continue
        if kind in ("unread", "form"):
            why = "The form of this gain is not known" if kind == "form" else "This theorem names no source"
            found[f"h.gain counts everything that the contract does, because nothing was looked at. {why}", None] = {}
            continue
        if kind == "chosen" and not x["spec"]:
            found["the statement means the same token in the whole history, because h.gain looks at one token. Nothing here says which token it is", None] = {}
            continue
        contract = contract_of(project, r["module"], x["spec"])
        if kind == "call":
            named = re.match(r"(?:safe)?(mint|burn)", method, re.I)
            kind = "other token" if token and field and field != token else form(x) if x["declared"] else named[1].lower() if named else kind
        *says, where, helps = GAPS.get(kind) or ("h.gain misses nothing here", f"the engine has found something of the kind {kind!r}", "{within}", None)
        words = dict(contract=contract, token=token or "the token", field=field, method=method, units=f"units of {field}" if field else "units", declared=x["declared"], standard=ERC20.get(method), within=f"{contract}.{x['within']}" if many else x["within"],
                     what=f"{field}.{method}" if field else f"{method} at an address that no field names")
        key = ", because ".join(says).format(**words), helps and helps.format(**words)
        found.setdefault(key, {})[f"{where.format(**words)}, {place(contract, x['line'])}"] = None
    return [dict(about="gain", says=says, places=list(places), helps=helps) for (says, helps), places in found.items()]


def own_units(project, r):
    """What is wrong with a statement about `h.gain G h.me`: it says nothing about the units of the contract itself."""
    for x in r["gaps"]:
        if x["kind"] == "me":
            contract, name = contract_of(project, r["module"], x["spec"]), x["spec"].removesuffix(".spec")
            fields = next((names[f"{name}.State"] for y in reached(project, r["module"]) for m in project.modules[y].messages if m["data"].startswith("hence-names ")
                           if f"{name}.State" in (names := json.loads(m["data"].removeprefix("hence-names ")))), [])
            yield dict(line=r["line"], mistaken=True, message=f"h.gain counts what {contract} asks other contracts to move, so h.gain G h.me says nothing about the units of {contract} itself. "
                       f"They stand in its own fields{': ' * bool(fields)}{', '.join(f'h.now.{y}' for y in fields)}")


def shares(jobs):
    """How many files of Lean are compiled at the same time: one for each 4 processors that this process may use, and for each 4 GB of
    memory. They share the memory."""
    return jobs or max(1, min(4, core.processors() // 4, (core.allowed() or 4096) // 4096))


def hunters(jobs):
    """How many searches run at the same time, all in one process of Lean. One with its solver takes about 40 MB, on top of the engine."""
    return jobs or max(1, min(core.processors(), ((core.allowed() or 4096) - 1024) // 100))


def abreast(project):
    """How many files can be compiled at the same time at most, because none of them needs another one."""
    depth = {}
    for x in project.order:
        depth[x] = 1 + max((depth[y] for n in x.imports if (y := project.module(n))), default=0)
    return max(Counter(depth.values()).values(), default=1)


LATE = "the limit in time"      # what `ran` says then
# Beside each search that found nothing, since the reader takes "open" for more than it is there.
SLOW = "this search ran interpreted and tried fewer histories than compiled tactics try in the same time, so it can have missed a counterexample that they find"
PARTS = "HenceSure"     # the modules about one source, which no file of a user imports


def identity(source):
    """What tells two sources apart: the text, and which contract of it is meant."""
    return core.digest(json.dumps([source["contract"], source["text"]]).encode())


def sure(project, name, text, version, prove, seconds, jobs):
    """Do the histories over a source leave a call out that the code would do? They have no call that breaks an invariant, and none at a
    place to which the source gives no meaning. The engine shows for each entry that it keeps the invariants, and joins this to one
    theorem, `Sure`. Or a search finds a call that breaks one, or neither. `prove` is false if only a call that breaks one matters.

    This reads the text that the audit has seen, and no file of the user takes part. What Lean has compiled is kept, since theorems
    change more often than sources. A file of the user could have written there too, so the theorem counts only after the same audit as
    those of the user, and `version` comes from the audit. The other records can only make the report say less."""
    digest = identity({"contract": name, "text": text})
    folder = project.keep / "sure" / core.digest(json.dumps([engine([KEPT, SEARCH]), digest, "version"]).encode())[:16]
    folder.mkdir(parents=True, exist_ok=True)
    try:
        old = json.loads((folder / "record.json").read_text())
    except (OSError, ValueError):
        old = {"entries": None, "rows": {}, "joined": None, "seconds": 0, "broken": None}
    row = {"contract": name, "sourceSha256": core.digest(text.encode())}

    def save():
        (folder / "record.json").write_text(json.dumps(old))

    def ran(module, *about, among=1, until=None):
        """What Lean prints about this module, and what to say if it did not reach its end. It shares the memory with those AMONG which it runs."""
        copy, object_ = folder / f"{PARTS}_{module}.lean", folder / f"{PARTS}_{module}.olean"
        copy.write_text("\n".join([*about, ""]))
        try:
            out, err, code, short = core.bounded("--json", f"--root={folder}", "-o", object_, copy, folders=[folder], among=among, until=until)
        except core.core_stop.Late:
            return [], LATE
        found = messages_of(out)
        faults = [core.plain(m["data"]) for m in found if m["severity"] == "error"]
        return found, short or (code or faults) and ("\n".join(faults) or err or f"exit code {code}").strip()[-500:]

    def said(found, word):
        return [json.loads(m["data"].removeprefix(f"hence-{word} ")) for m in found if m["data"].startswith(f"hence-{word} ")]
    if old["entries"] is None:
        (folder / "Source.hence").write_text(text)
        # The proofs need the specification that `hence_import` writes out. Of one that is still to be parsed the kernel would run the parser.
        with step(f"reading {name}"):
            found, why = ran("Source", f"import {KEPT}", f'hence_import {name} as C from "Source.hence"',
                             'run_cmd Lean.logInfo m!"hence-entries {(Lean.toJson ((Hence.Core.Spec.allEntries C.spec).map fun (x,_,m) => (x,(toString (repr m.body)).length))).compress}"')
        if why:
            return row | {"invariants": "open", "open": [], "unclear": [], "late": [], "why": [f"{the_limit()} was reached" if why is LATE else why]}
        old["entries"], old["sizes"] = map(list, zip(*said(found, "entries")[0]))
        save()
    entries = old["entries"]
    row |= {k: v for k, v in version.items() if v}
    def unanswered():
        """The limits count work and not seconds, so an answer is the same every time. Without one the memory of that moment can be the reason."""
        return [i for i in range(len(entries)) if "kept" not in old["rows"].get(str(i), {})]
    if prove and not old["broken"] and unanswered():
        # A large method takes about 4 GB. What did not end beside others is tried once more alone.
        room = 8 if core.memory else (core.allowed() or 32768) // 4096
        many = jobs or max(1, min(8, room, core.processors() // 3))
        say(f"showing that the histories of {name} leave no call out: {len(entries)} entries, {min(many, len(entries))} at once. What is shown is kept for this source",
              sys.stderr)
        old["joined"] = None
        # The end of the time is for what follows. One long method leaves the others half of it.
        end, busy, waits, tried_now = core.deadline - 6 * minutes, {}, [], set()

        def keeps(i, among):
            waits.remove(i)
            busy[i] = monotonic()
            try:
                return ran(f"Entry{i}", f"import {PARTS}_Source", f"import {KEPT}", f"hence_keeps {i + 1} of {len(entries)} C.spec", among=among,
                           until=min(end, monotonic() + 30 * minutes) if waits else end), monotonic() - busy[i]
            finally:
                del busy[i]

        def shown_so_far():
            now = sorted(busy.copy(), key=busy.get)
            return f"{sum('kept' in x for x in old['rows'].copy().values())} of {len(entries)} done" + (
                f", busy with {', '.join(entries[i] for i in now[:3])}" + f" and {len(now) - 3} more" * (len(now) > 3) if now else "")
        with step(f"{name}: showing that every call keeps the invariants", shown_so_far):
            for at_once in dict.fromkeys((many, 1)):
                # More time comes with another run. The methods that have had none yet are first in it, and of those the short ones.
                todo = sorted((i for i in unanswered() if i not in tried_now or "late" not in old["rows"][str(i)]), key=lambda i: (round(old["rows"].get(str(i), {}).get("late", 0)), old["sizes"][i]))
                waits[:] = todo
                with ThreadPoolExecutor(at_once) as pool:
                    runs = {pool.submit(keeps, i, max(1, min(at_once, len(todo)))): i for i in todo}
                    for run in as_completed(runs):
                        ((found, why), took), i = run.result(), runs[run]
                        answer = next(iter(said(found, "kept")), {})
                        tried_now.add(i)
                        # Without memory Lean can still say something, but it does not know its limit.
                        old["rows"][str(i)] = answer if "kept" in answer else {"entry": entries[i]} | (
                            {"late": max(took, old["rows"].get(str(i), {}).get("late", 0))} if why is LATE else {"why": why or answer.get("why") or "Lean said nothing"})
                        save()
    rows = [old["rows"][str(i)] for i in range(len(entries)) if str(i) in old["rows"]]
    late = [x["entry"] for x in rows if "late" in x]
    if prove and not old["broken"] and old["joined"] is None and not late:
        there = [i for i in range(len(entries)) if old["rows"].get(str(i), {}).get("kept")]
        with step(f"{name}: joining the proofs of its {len(entries)} entries"):
            found, why = ran("All", f"import {PARTS}_Source", *[f"import {PARTS}_Entry{i}" for i in there], f"import {KEPT}", "hence_sure C.spec")
        joined = next(iter(said(found, "sure")), {"sure": False, "unclear": []}) | ({"why": f"{the_limit()} was reached before the proofs of the methods were joined" if why is LATE else why} if why else {})
        if not why:
            old["joined"] = joined
            save()
    else:
        joined = old["joined"] or {"sure": False, "unclear": []}
    if joined["sure"]:
        try:
            with grace():
                theorems, texts, why = audited([folder], "--results", f"{PARTS}_All", "--help", f"{PARTS}_Source", *[f"{PARTS}_Entry{i}" for i in range(len(entries))])
        except core.core_stop.Late:
            theorems, texts, why = None, None, f"{the_limit()} was reached"
        for x in theorems or ():
            behind = x["read"].get(x["sure"], {})
            if behind.get("sha") == digest and behind.get("compared") is True and not x["foreign"] and x["open"] is False and rests(x):
                return row | {"invariants": "shown", "native": x["native"], "solvers": x["solvers"]}
        joined = joined | {"why": f"the theorem was there, and the check of it failed. {why or 'It rests on something else'}"}
    # If all are kept there is no such call, and something else is missing.
    if not old["broken"] and seconds > old["seconds"] and not (len(rows) == len(entries) and all(r.get("kept") for r in rows)):
        with step(f"{name}: looking for calls that break an invariant"):
            found, why = ran("Search", f"import {PARTS}_Source", f"import {SEARCH}", f"set_option hence.refute.seconds {seconds}",
                             f"set_option hence.refute.jobs {hunters(jobs)}", "hence_invariants C.spec")
        if not why and (x := next(iter(said(found, "searched")), None)) and "why" not in x:
            old |= {"seconds": seconds, "restriction": x.get("restriction"), "broken": x["invariant"] | {"text": x["text"]} if "invariant" in x else None}
            save()
    if old["broken"]:
        return row | {"invariants": "broken", "counterexample": old["broken"]}
    if not prove:
        return None
    # A `?` that gets its value from the invariants: without them it can have any value, so numbers against such an entry say nothing.
    free = {x["entry"] for x in joined.get("unclear", []) if x["free"]}
    # Which updates meet is only asked once all entries are shown. Then the answer names the method.
    meets = re.fullmatch(r"C\.(.+)\.clear is not shown", joined.get("why", "").strip())
    unclear = [x for x in joined.get("unclear", []) if x["entry"] in free or not joined.get("missing") and (not meets or x["entry"].partition("(")[0] == meets[1])]
    return row | {"invariants": "open", "open": [x for y in rows if y["entry"] not in free for x in y.get("open", [])], "unclear": unclear, "late": late,
                  "why": [f"{y['entry']}: {y['why']}" for y in rows if "why" in y] + ([joined["why"]] if "why" in joined and not unclear else []) +
                         ["an invariant with nondecreasing can have no value"] * (joined.get("even") is False) +
                         ([old["restriction"]] if old.get("restriction") else [])}


def other_code(x, version, place):
    """The conditions of a theorem about a contract with versions. What happens after an upgrade is in no history."""
    if y := version["replaced"]:
        yield dict(about="code", says=f"nobody replaces the code of {x}, because other code can do anything", places=[f"{y['method']} replaces it, {place(y['line'])}"], helps=None)
    if y := version["from"]:
        yield dict(about="creation", says=f"{x} was created with its own constructor. After an upgrade it begins with what {y} has stored, and no history shows that")


def not_kept(source, place):
    """The condition of a theorem about a source, if nobody has shown that its histories are complete."""
    found = {}
    for x in source["open"]:
        found.setdefault((x["entry"], x["line"]), []).append(x["claim"])
    said = [f"{entry} in {place(line)} may break the invariant{'s'[:len(set(claims)) > 1]} in {' and '.join(place(x) for x in sorted(set(claims)))}, and the histories have no such call"
            for (entry, line), claims in found.items()]
    said += [f"{x['entry']}{x['line'] and ' in ' + place(x['line']) or ''}: {x['why']}" for x in source["unclear"]] + [x.strip().splitlines()[0] for x in source["why"]]
    if late := source["late"]:
        said.append(f"Not shown within {the_limit()}: every call of {listed(late if len(late) < 7 else [*late[:5], f'{len(late) - 5} more'])} keeps the invariants")
    return (f"the histories contain every call that {source['contract']} allows. This was not shown. {'. '.join(said)}. "
            "The package of the contract shows it too, with --package")


def search(project, seconds, jobs, begin=""):
    """Look for a counterexample to each theorem that has no proof, and for a history that meets the premises of each that has one.
    The modules with the refutations, and what was said. Each file is searched alone, since two of them can use one name for two things."""
    texts = {x.name: x.text for x in project.results}
    # A search has threads of its own, so one runs after the other.
    found, against = {}, []
    for m in placed(project) if seconds else []:
        module = m["module"]
        rows = [(r["open"], r["name"]) for r in m["rows"] if not r["unclear"] and module in texts and written(texts[module], r["line"], r["column"]) != "part"]
        if not rows:
            continue
        # A history that breaks a theorem stays true, also if the next search is shorter.
        broken = project.keep / "said" / f"hence_broken_{core.digest(json.dumps([engine([SEARCH]), module, project.modules[module].key]).encode())[:16]}.json"
        # A history that meets the premises is found at once. A search without a result takes all of its seconds, so one run of Lean has
        # only as many theorems as fit into two minutes. What it has found is kept.
        rows.sort(key=lambda x: x[0])
        said, many = {}, max(1, 120 // seconds)
        for i in range(0, len(rows), many):
            own, some = searched(project, module, rows[i:i + many], seconds, jobs, refuted(project, broken), begin)
            against += own
            said |= some
        if blank := [name for is_open, name in rows if not is_open and not said[name].get("met")]:
            said = {name: x | shown_.get(name, {}) for shown_ in [emptied(project, module, blank)] for name, x in said.items()}
        found |= {(module, name): x for name, x in said.items()}
        broken.write_text(json.dumps({name: x for name, x in said.items() if "counterexample" in x}))
    return against, found


def result(project, module):
    """What a search has said that left this module, or None if the module is not the one that it has left."""
    try:
        old = json.loads((project.keep / "said" / f"{module}.json").read_text())
        return old["said"] if old["olean"] == core.digest((project.keep / "lean" / f"{module}.olean").read_bytes()) else None
    except (OSError, ValueError, KeyError):
        return None


def refuted(project, broken):
    """The theorems of a file that an earlier search has refuted, each with the module where the refutation stands."""
    try:
        return {name: x for name, x in json.loads(broken.read_text()).items() if result(project, x["module"]) is not None}
    except (OSError, ValueError, KeyError):
        return {}


def answers(project, own, about, wanted, until=None):
    """Runs Lean on this text as the module `own`, which says something about each of the theorems, and keeps that. Or why there is nothing."""
    object_, record, copy = (project.keep / folder / f"{own}{end}" for folder, end in (("lean", ".olean"), ("said", ".json"), ("text", ".lean")))
    for y in (object_, record, copy):
        y.parent.mkdir(parents=True, exist_ok=True)
    copy.write_text(about)
    out, err, code, short = core.bounded("--json", f"--root={project.keep / 'text'}", "-o", object_, copy, folders=[project.keep / "lean"], until=until)
    # The files of the user are loaded here with all their code, which can disturb the search. Then there was none, and that is all.
    said = [json.loads(m["data"].removeprefix("hence-searched ")) for m in messages_of(out) if m["data"].startswith("hence-searched ")]
    if code or short or [x["theorem"] for x in said] != wanted or not object_.is_file():
        return None, short or core.plain("\n".join(m["data"] for m in messages_of(out) if m["severity"] == "error") or err or "it did not reach its end").strip()[-500:]
    record.write_text(json.dumps({"said": said, "olean": core.digest(object_.read_bytes())}))
    return said, None


def emptied(project, module, names):
    """For proved theorems without an example: whether it can be shown that there is none. It takes a minute at most, and mostly seconds."""
    about = "\n".join([f"import {module}", f"import {SEARCH}", "hence_empty " + ", ".join(map(core.quote, names)), ""])
    own = f"hence_empty_{core.digest(json.dumps([engine([SEARCH]), about, project.modules[module].key]).encode())[:16]}"
    if (said := result(project, own)) is None:
        try:
            with step(f"{shown(project.modules[module].path)}: whether {', '.join(names[:3])}{f' and {len(names) - 3} more' * (len(names) > 3)} can have an example"):
                said, _ = answers(project, own, about, names, min(core.deadline, monotonic() + 60))
        except core.core_stop.Late:
            said = None
    return {name: {"empty": x["empty"]} for name, x in zip(names, said or ()) if x.get("empty")}


def stopped(project, module):
    """The methods at which the proof of a theorem has stopped, as its tactic names them. If the theorem is false, its counterexample probably ends
    in one of them, so the search tries that first. This only decides where it looks."""
    x = project.modules[module]
    rows = sorted((r["line"], r["name"]) for m in placed(project) if m["module"] == module for r in m["rows"])
    found = {}
    for m in x.messages:
        above = [name for line, name in rows if line <= m["pos"]["line"]]
        if m["severity"] == "error" and above:
            found.setdefault(above[-1], []).extend(re.findall(r"^([A-Za-z_]\w*): could not show", core.plain(m["data"]), re.M))
    return {name: " ".join(dict.fromkeys(methods)) for name, methods in found.items() if methods}


def creations(packages):
    """The creations that the reports of these packages show, for the search to begin with. It plays them itself, so nothing rests on them."""
    out = []
    for path in packages:
        try:
            x = json.loads((path / "hints.json").read_text())["example"]
            numbers = [x["sender"], x["value"], x["time"], *x["arguments"]]
        except (OSError, ValueError, KeyError, TypeError):
            continue    # Whether this is a package is said later.
        if all(type(n) is int and n >= 0 for n in numbers):
            out.append(" ".join(map(str, numbers)))
    return ";".join(out)


def searched(project, module, rows, seconds, jobs, known, begin=""):
    """The modules with the refutations for one file, and what was said about each theorem."""
    ends = stopped(project, module)

    def asked(rows):
        """The text of a search for these theorems, the name of its module, and the theorems in their order."""
        parts = [(command, names) for command, wanted in (("hence_refute", True), ("hence_meets", False)) if (names := [name for is_open, name in rows if is_open is wanted])]
        about = "\n".join([f"import {module}", f"import {SEARCH}", f"set_option hence.refute.seconds {seconds}", f"set_option hence.refute.jobs {jobs}",
                           *([f'set_option hence.refute.creations "{begin}"'] if begin else []),
                           *[f"set_option hence.refute.ends {core.quote(ends[name])} in\nhence_refute {core.quote(name)}" if name in ends else f"hence_refute {core.quote(name)}"
                             for command, names in parts if command == "hence_refute" for name in names],
                           *["hence_meets " + ", ".join(map(core.quote, names)) for command, names in parts if command == "hence_meets"], ""])
        own = f"hence_refuted_{core.digest(json.dumps([engine([SEARCH]), about, project.modules[module].key]).encode())[:16]}"
        return about, own, parts, [name for _, names in parts for name in names]
    known = {name: x for name, x in known.items() if (True, name) in rows}
    modules = sorted({x["module"] for x in known.values()})
    about, own, parts, wanted = asked(rows)
    # Either the same search has run before, or what is known need not be searched.
    if (said := result(project, own)) is None and known:
        about, own, parts, wanted = asked([(is_open, name) for is_open, name in rows if name not in known])
        if not wanted:
            return modules, known
        said = result(project, own)
    if said is None:
        if parts[0][0] == "hence_refute":
            many = len(parts[0][1])
            say(f"{shown(project.modules[module].path)}: looking for counterexamples to {many} theorem{'s'[:many > 1]} without a proof, up to {seconds} seconds each",
                  sys.stderr)
        try:
            with step(f"{shown(project.modules[module].path)}: searching histories for {', '.join(wanted[:3])}{f' and {len(wanted) - 3} more' * (len(wanted) > 3)}"):
                said, why = answers(project, own, about, wanted)
        except core.core_stop.Late:
            return modules, known | {name: {"why": f"{the_limit()} was reached"} for name in wanted}
        if why:
            return modules, known | {name: {"why": f"it failed. {why}"} for name in wanted}
    return sorted({*modules, own}), {name: x | {"module": own} for name, x in zip(wanted, said, strict=True)} | known


def placed(project):
    """What each compiled file says about its theorems: where they stand, and which have no proof. This only helps the reader and
    the search. The status of a theorem comes from `audit`."""
    # The command that says it stands behind the text of the user. Whatever has this form elsewhere is a line of the user.
    return [dict(module=x.name, rows=json.loads(m["data"].removeprefix("hence-theorems "))) for x in project.order for m in x.messages
            if m["data"].startswith("hence-theorems ") and m["pos"]["line"] > x.text.count("\n") + 1]


def definitions(project):
    """Where the definitions of the user stand."""
    return {(x.name, name): line for x in project.order for m in x.messages if m["data"].startswith("hence-definitions ") and m["pos"]["line"] > x.text.count("\n") + 1
            for name, line in json.loads(m["data"].removeprefix("hence-definitions ")).items()}


def audited(folders, *args):
    """What compiled theorems rest on, with the sources behind them. This is what decides. scripts/core_theorem.lean runs as a program
    of its own if there is a C compiler."""
    path = core.compiled and core.core_native.program("core_theorem")
    if path:
        run = core.core_stop.output([*core.BOUND, str(path), *args], until=core.deadline, cwd=core.ROOT, env=core.environment(folders))
        out, err, code, short = run.stdout, run.stderr, run.returncode, None
    else:
        out, err, code, short = core.bounded("--run", core.ROOT / "scripts/core_theorem.lean", *args, folders=folders)
    if code or short or not out.strip():
        return None, None, short or (err or out).strip()[-2000:] or f"exit code {code}"
    rows, read = [], {}
    for part in json.loads(out.splitlines()[-1]):
        behind = {r["spec"]: r | ({"sha": identity(r), "sourceSha256": core.digest(r["text"].encode())} if "text" in r else {}) for r in part["sources"]}
        read |= {r["sha"]: r for r in behind.values() if "sha" in r}
        rows += [r | {"about": [dict(spec=n, contract=behind[n].get("contract"), sourceSha256=behind[n].get("sourceSha256")) for n in r["about"]], "read": behind} for r in part["theorems"]]
    return rows, read, None


def audit(project, own, certificate=None, against=()):
    """What the theorems of the project rest on. The certificate is in the folder `own`, which comes before that of the project."""
    results = [x.name for x in project.results if not x.late]
    if not results:
        return [], {}
    with grace(), step("checking what the theorems rest on"):
        rows, read, why = audited([own, project.keep / "lean"], *(["--package", certificate] if certificate else []), "--results", *results,
                                  "--help", *[x.name for x in project.order if x.name not in results and not x.late], *against)
    if why:
        raise RuntimeError(f"the compiled theorems could not be checked: {why}")
    return rows, read


def reached(project, module):
    """A module of the project and all of the project that it imports."""
    found, waiting = set(), [module]
    while waiting:
        # A module of a library has no file here.
        if (name := waiting.pop()) not in found and (x := project.modules.get(name)):
            found.add(name)
            waiting += x.imports
    return found


def rests(r):
    """Every axiom behind a proof is one of the logic, a result that was computed again, or an answer that a solver has given again."""
    x = r["rests"]
    return r["axioms"] == [] and len(r["native"]) == x["native"] and len(r["solvers"]) == x["solvers"] and x["all"] == x["logic"] + x["native"] + x["solvers"]


# The checks of a theorem. "proved" is printed only if each one that is needed has answered with this value. Every other answer is a list of
# conditions and faults. No answer, an empty list or an exception is no confirmation: the report then says which check is missing.
CONFIRMED = object()


def fault(r, text):
    return dict(line=r["line"], message=text, mistaken=True)


def its_proof(x):
    # A theorem that is open, false or rests on an axiom has a status of its own.
    return CONFIRMED if x.r["open"] is False and x.r["refuted"] is False and rests(x.r) else None


def its_statement(x):
    return CONFIRMED if x.r["unclear"] is False and x.place["unclear"] is False else [fault(x.r, UNCLEAR)] if x.r["unclear"] is True or x.place["unclear"] is True else None


def its_text(x):
    """The text of the statement, read by Lean without the files, is the statement. Lean prints neither instances nor many types, and what looks like
    `n ≤ 5` can say something else. Then the report has the full form too, and that one is the statement."""
    same = x.r["same"]
    return CONFIRMED if same is True else [dict(about="text", says="it says what its text says. Read again, the text is another statement or none, so compare it with the full form")] if same is False else None


def its_words(x):
    """Every definition behind the statement is that of the engine, or what an import has made of a source, or it is listed."""
    r, words = x.r, x.r["words"]
    faults = [fault(r, f"{u['name']} is a definition of this project. Names in Hence belong to the engine, so give it another one") for u in r["uses"] if u["engine"]]
    faults += [fault(r, f"{n} is not the one that hence_import makes, so the words of this theorem can mean something else than they seem to") for n in r["foreign"]]
    return faults or (CONFIRMED if words["listed"] == len(r["uses"]) and words["all"] == words["made"] + words["listed"] + words["parts"] else None)


def what_it_is_about(x):
    """It names a source, or speaks about no contract, or about every contract without a name."""
    # `specs` looks at each term that is a specification, also at one that a theorem says to exist and a general function of Lean picks.
    if x.r["handmade"] is True or x.r["specs"] is False:
        # What a term picks can be the specification of a source all the same, for example the field of a structure. A statement that Lean could
        # not read has an error already, and what stands in the gap says nothing.
        return [] if x.r["foreign"] or x.r["unclear"] is True or x.place["unclear"] is True else [fault(x.r, "it speaks about a specification that hence_import has not made, so no source stands behind it" if x.r["handmade"] is True else
                                                "it speaks about a specification without its name, so the report cannot say which source stands behind it. Write the name that hence_import has made, "
                                                "such as Vault.spec, or a variable for every specification")]
    return CONFIRMED if x.r["handmade"] is False and x.r["specs"] is True and (x.sources or x.r["contract"] is False or x.r["anyone"] is True) else None


def its_names(x):
    if not x.r["strings"]:
        return CONFIRMED if x.r["strings"] == [] else None
    says = unknown([x.r["read"][n] for n in x.sources], x.r["strings"])
    return [dict(about="names", says=says)] if says else CONFIRMED


def its_assumptions(x):
    """The report says what the statement takes for granted, and what a source assumes about others."""
    return CONFIRMED if isinstance(x.r["granted"], list) and all("assumes" in x.r["read"][n] for n in x.sources) else None


def its_history(x):
    if x.r["met"] is True and x.tried.get("met") is True:
        return CONFIRMED
    names = " and ".join(dict.fromkeys(map(x.contract, x.sources)))
    why = "an example was found, and the check of it did not accept it" if x.tried.get("met") else " ".join(x.tried.get("why", "there was no search").partition("\n\nHint:")[0].split())
    return [dict(about="history", says=NOT_CREATED.format(names) if x.tried.get("created") is False else NOT_MET if x.tried.get("met") is False else f"{NOT_KNOWN}: {why}")]


def its_gains(x):
    if x.r["gaps"]:
        return [*own_units(x.project, x.r), *unseen(x.project, x.r)] or None
    return CONFIRMED if x.r["gaps"] == [] and x.r["gains"] > 0 else None


def its_own_calls(x):
    """A call of a contract to itself has the contract as its caller, which is no member of any group. `h.others` knows that, and a premise in
    other words can leave such a call out. The audit names these calls for every statement that speaks about more than the states of a history."""
    if x.r["own"] == []:
        return CONFIRMED if x.r["others"] in (True, False) else None
    found = {}
    for y in x.r["own"]:
        contract = x.contract(y["spec"])
        within = f"{contract}.{y['within']}" if len(x.r["about"]) > 1 else y["within"]
        found.setdefault(contract, {})[f"{within} calls {y['method']}, {x.at(y['spec'])(y['line'])}"] = None
    return [dict(about="gain", says=f"{name} does not call itself here, because the caller of such a call is the contract, and a premise about all callers can leave it out. h.others = [] does not", places=list(at)) for name, at in found.items()] or None


def its_own_views(x):
    """In a common history no contract is its own caller. On the chain a contract that waits for a view of its own gets the answer."""
    if x.r["mirrored"] is None:
        return None
    found = {}
    for y in x.r["mirrored"]:
        name = x.contract(y["spec"])
        found.setdefault(name, {})[f"{name}.{y['within']} calls {y['method']}, {x.at(y['spec'])(y['line'])}"] = None
    return [dict(about="views", says=f"{name} never asks a view of its own. On the chain the view answers, and no history has such a call", places=list(at),
                 helps="The search for a history that breaks a theorem plays no such call either") for name, at in found.items()] or CONFIRMED


def nobody_meanwhile(x):
    """No history of several contracts has a call that comes in while one of them waits. A lock gives that, and so do the sources if nobody whom the
    contract asks can call it back. Otherwise it is a condition for each such contract."""
    found = []
    for y in x.r["unlocked"]:
        if y["never"] is True:
            continue
        name = x.contract(y["spec"])
        back = [f"{name}.{z['within']} asks {x.contract(z['asked'])} for {z['method']}, {x.at(y['spec'])(z['line'])}, and {x.contract(z['by'])} can call {z['into']} of {name} before the answer. "
                "The theorem says nothing about histories in which it does" for z in y["back"]]
        found.append(dict(about="waiting", says=f"nobody calls {name} while it waits for another contract to answer: no user, no other contract of this history and not {name} itself, not even for a view", places=back,
                          helps=f"A lock in {name} makes sure of it. So does a premise such as h.pool.start.coin = h.coin.me for every contract that {name} asks, if none of them asks anybody"))
    return found or CONFIRMED


def its_source(x, name):
    source = x.r["read"][name]
    if source["compared"] is False:
        return [fault(x.r, f"the source of {x.contract(name)} could not be imported again, so nobody knows whether the words of this theorem are those of its text")]
    return CONFIRMED if source["compared"] is True and source["sha"] == identity(source) else None


def carried(x, name):
    """The package of this contract has shown what the last three checks ask: its runtime code is the same at the end of every history, and every
    successful call stands in it. The package says nothing about another contract of the theorem."""
    return (x.r["name"], x.r["module"], name) in x.carried


def its_constructor(x, name):
    if carried(x, name):
        return CONFIRMED
    asks = x.r["read"][name]["asks"]
    return [fault(x.r, f"{x.at(name)(y['line'])}: {y['why']}") for y in asks] or (CONFIRMED if asks == [] else None)


def its_invariants(x, name):
    if carried(x, name):
        return CONFIRMED
    kept = x.kept[x.r["read"][name]["sha"]]
    return {"shown": CONFIRMED, "open": [dict(about="invariants", says=not_kept(kept, x.at(name)))] if kept["invariants"] == "open" else None}.get(kept["invariants"])


def its_code(x, name):
    if carried(x, name):
        return CONFIRMED
    version = x.r["read"][name]["version"]
    found = list(other_code(x.contract(name), version, x.at(name)))
    return found or (CONFIRMED if version["replaced"] is None and version["from"] is None else None)


# What each check confirms, when a theorem needs it, and the check. Those with `each` are asked for each source that the theorem names.
always, on_contracts = lambda x: True, lambda x: x.sources != []
CHECKS = [
    ("the proof is complete and rests on no axiom", always, its_proof),
    ("the statement has no error", always, its_statement),
    ("the text shown is the statement", always, its_text),
    ("every word of the statement is known", always, its_words),
    ("it speaks about a source of the project, or about none", always, what_it_is_about),
    ("a history meets its premises", on_contracts, its_history),
    ("each method or field that it names is in the source", lambda x: x.r["contract"] is not False or x.sources, its_names),
    ("the report names what it takes for granted", always, its_assumptions),
    ("h.gain misses nothing here", lambda x: x.r["spoken"] != 0 or x.r["gains"] != 0 or x.r["gaps"] != [], its_gains),
    ("no premise about all callers leaves out a call of the contract to itself", always, its_own_calls),
    ("a common history has every call of its contracts to their own views", always, its_own_views),
    ("nobody calls a contract of this history while it waits", lambda x: x.r["together"] is not False, nobody_meanwhile),
]
EACH = [
    ("the source of {} is the text that was read", its_source),
    ("the constructor of {} asks nobody", its_constructor),
    ("nobody replaces the code of {}", its_code),
    ("the histories of {} contain every call", its_invariants),
]
NOT_SHOWN = "not shown"


def judged(x):
    """What the checks say about a theorem: its conditions and its faults. Without any the theorem is proved."""
    def asked(name, needed, check):
        try:
            answer = check() if needed() else CONFIRMED
            if answer is CONFIRMED:
                return []
            if isinstance(answer, list) and answer and all(isinstance(y, dict) and ("message" in y or "says" in y) for y in answer):
                return answer
        except (KeyError, IndexError, AttributeError, TypeError, ValueError):
            pass
        return [dict(about="check", says=f"{NOT_SHOWN}: {name}")]
    found = [y for name, needed, check in CHECKS for y in asked(name, lambda: needed(x), lambda: check(x))]
    found += [y for source in x.sources for name, check in EACH for y in asked(name.format(x.contract(source)), lambda: True, lambda: check(x, source))]
    return [y for y in found if "says" in y], [y for y in found if "message" in y]


def check(project, packages, limit, clock, jobs, seconds, accepted=()):
    """A row for each theorem, the errors that belong to none, and a row for each source that a theorem needs."""
    known = {}
    with alone(project):
        # All searches run in one Lean.
        compile_all(project, shares(jobs))
        against, tried_ = search(project, seconds, hunters(jobs), creations(packages))
        found, late = [], any(x.late for x in project.order)
        files = {(x.name, row["name"]): x.path.parent / row["file"] for x in project.order for row in read(x.messages)}
        subjects = {(x.name, row["name"]): row["contract"] for x in project.order for row in read(x.messages)}
        if packages:
            with grace():
                known = {name: json.loads(core.specification(file.resolve(), f"--contract={subjects[name]}")) for name, file in files.items()}
        # Only now, when no file of the user runs any more.
        with TemporaryDirectory(prefix="hence-theorem-") as own:
            if packages:
                try:
                    with grace():
                        given = received(packages, known)
                except core.Rejected:
                    # The theorems about a package can stand in a file that was not finished.
                    if not late:
                        raise
                    given = []
                found = [(path, *package(Path(own), path, spec, parts, limit, clock), spec) for path, spec, parts in given]
            try:
                audits = [(x, *audit(project, Path(own), x and x[1], against)) for x in found or [None]]
            except core.core_stop.Late:
                audits = [(None, [], {})]
                for x in project.results:
                    x.late = x.late or "the check of what it rests on did not end"
            _, first, texts = audits[0]
            places = {(m["module"], r["name"]): {k: r[k] for k in ("line", "column", "last", "doc", "unclear", "texts")} for m in placed(project) for r in m["rows"]}
            theorems, more = [], []
            for r in first:
                place = places.get((r["module"], r["name"])) or dict(line=1, column=0, last=0, doc=None, unclear=False, texts=[])
                by = written(project.modules[r["module"]].text, place["line"], place["column"]) if place["last"] else "part"
                row = r | {k: v for k, v in place.items() if k != "unclear"} | {"place": place, "by": by}
                if by != "part":
                    # An import can stand behind a macro too.
                    theorems += [row] if r.get("made") is not True else []
                elif r.get("made") is not True and (r.get("open") is not False or r.get("axioms") != []):
                    more.append(row)
            # Lean and the engine make theorems too, and nobody reads them. One without a proof is said, except as a part of a theorem that says it.
            theorems += [r for r in more if not any(r["module"] == t["module"] and r["name"].startswith(t["name"] + ".") and (t.get("open") is not False or t.get("axioms") != [])
                                                    for t in theorems)]
            # Every successful call of the bytecode is in the life of the contract, so no call can hide behind an invariant there. A theorem can
            # speak about other contracts too, and the package says nothing about them.
            carried = {(y["name"], y["module"], y.get("carries")) for _, a, _ in audits for y in a if y.get("deployed") is True}

            def unread(r):
                return r["place"]["unclear"] or r.get("unclear") or any(x.get("kind") == "me" for x in r.get("gaps", ()))

            def named(r):
                """The sources that a theorem names, or that its proof uses."""
                return list(dict.fromkeys([*[x["spec"] for x in r["about"]], *r["named"]]))
            needs = {}
            for r in theorems:
                if not r.get("refuted") and not unread(r):
                    # Where an answer is missing, no source is looked at, and `judged` says so.
                    for spec in named(r) if {"about", "named"} <= r.keys() else ():
                        if "sha" in (source := r["read"].get(spec, {})) and (r["name"], r["module"], spec) not in carried:
                            name, prove = needs.get(source["sha"], (source["contract"], False))
                            needs[source["sha"]] = name, prove or not r.get("open")
            kept_ = {digest: x for digest, (name, prove) in needs.items() if (x := sure(project, name, texts[digest]["text"], texts[digest].get("version") or {}, prove, seconds, jobs))}
    rows, spoken = [], set()

    def file_of(r, spec):
        """The file of a source that a theorem speaks about, or None if no import of this project has made it."""
        return next((files[m, x] for m in reached(project, r["module"]) for x in (spec.removesuffix(".spec"),) if (m, x) in files), None)

    for digest, x in kept_.items():
        x["files"] = sorted({shown(path.resolve()) for r in theorems for spec, y in (r.get("read") or {}).items() if y.get("sha") == digest and (path := file_of(r, spec))})
    errors, own_ = all_problems(project), definitions(project)

    def inside(p, r):
        return p["module"] == r["module"] and r["line"] <= p["line"] <= r["last"]

    def public(p):
        return {k: v for k, v in p.items() if k not in ("module", "mistaken")}
    # An error in what the theorems import, or outside of every theorem.
    # Lean forgets a theorem if it cannot read its statement.
    lost = [dict(module=x.name, name=name, line=line, last=command(x.text.splitlines(), line)[1]) for x in project.results if not x.late for name, line in declared(x.text)]
    # Every theorem of the text has its row. If the audit has none, that is said.
    lost = [r for r in lost if not any(inside(r, y) for y in theorems)]
    outside = [p for p in errors if "follows" not in p and not any(inside(p, r) for r in [*theorems, *lost])]
    loose = [public(p) for p in outside]

    def unsure(r):
        """An error outside of every theorem, in the file of this one or in a file that it imports. A name can stand for something else after it."""
        found = next((p for name in sorted(reached(project, r["module"]), key=lambda x: x != r["module"]) for p in outside if p["module"] == name), None)
        if not found:
            return []
        place = f"{'' if found['module'] == r['module'] else shown(project.modules[found['module']].path) + ', '}line {found['line']}"
        return [dict(line=r["line"], message=f"repair {place} first. After an error a name can stand for something else")]

    def faults_in(r):
        faults = [p for p in errors if inside(p, r)]
        if cause := next((p["follows"] for p in faults if "follows" in p), None):
            name, x, line = cause
            place = f"{'' if x.name == r['module'] else shown(x.path) + ', '}line {line}"
            return [dict(line=r["line"], message=f"{name} could not be read, see {place}", mistaken=any(p.get("mistaken") for p in faults))]
        return faults
    for r in lost:
        faults = faults_in(r) or [dict(line=r["line"], message=f"{NOT_SHOWN}: this theorem was not found in what Lean has compiled, so nothing was checked")]
        rows.append(bare(project.modules[r["module"]], r["name"], r["line"], status="error", errors=[public(p) for p in faults], search={"why": UNCLEAR}))

    def row_sources(r):
        return [(m, spec.removesuffix(".spec")) for m in reached(project, r["module"]) for spec in named(r)]

    def row_of(r):
        module = project.modules[r["module"]]
        if r["refuted"] and not r["open"] and not r["axioms"]:
            raise RuntimeError(f"{r['name']} is proved and refuted. This is a contradiction, and nothing here can be believed. Please report it")
        tried = tried_.get((r["module"], r["name"]), {})
        x = SimpleNamespace(project=project, r=r, place=r["place"], sources=named(r), kept=kept_, carried=carried, tried=tried,
                            contract=lambda spec, r=r: contract_of(project, r["module"], spec), at=lambda spec, r=r, module=module: lines(project, module, contract_of(project, r["module"], spec)))
        conditions, wrong = judged(x)
        broken = [kept_[sha] for spec in x.sources if (r["name"], r["module"], spec) not in carried and (sha := r["read"][spec].get("sha")) in kept_ and kept_[sha]["invariants"] == "broken"]
        faults = faults_in(r)
        uses = [dict(name=u["name"], file=shown(project.modules[u["module"]].path), line=own_.get((u["module"], u["name"])) or places.get((u["module"], u["name"]), {}).get("line"), like=u["like"], says=u["says"]) for u in r["uses"]]
        # A statement with an error has said it already.
        faults += [p for p in wrong if p["message"] != UNCLEAR or not faults]
        mistaken = bool(wrong) or any(p.get("mistaken") for p in faults)
        status = "error" if mistaken else "false" if r["refuted"] else "error" if broken else "open" if r["open"] else "assumed" if r["axioms"] else "proved"
        # A theorem whose premises never hold together is proved and says nothing.
        empty = status == "proved" and tried.get("empty") or None
        status = "error" if empty else status
        blocked = unsure(r) if status in ("proved", "assumed") else []
        if blocked:
            status, faults = "error", faults + blocked
        tried = {"why": UNCLEAR} if mistaken else tried
        if "text" in tried:
            tried = tried | {"text": told(line_places(project, module), tried["text"], tried["contract"])}
        granted = r["granted"] + [f"every answer to {a['method']} fulfils {a['name']}: {a['condition']}" for y in x.sources for a in r["read"][y].get("assumes") or ()]
        row = dict(name=r["name"], file=shown(module.path), line=r["line"], status=status, together=r["together"], doc=r["doc"] and r["doc"].strip(), statement=r["statement"], full=r["full"], by=r["by"],
                   about=r["about"], errors=[public(p) for p in faults], uses=uses,
                   waits=[dict(name=w["name"], file=shown(project.modules[w["module"]].path), line=places[w["module"], w["name"]]["line"])
                          for w in r["waits"] if (w["module"], w["name"]) in places],
                   ready=r["ready"], granted=granted, keeps=r["keeps"], axioms=r["axioms"], native=r["native"], solvers=r["solvers"], packages=[],
                   broken=[] if mistaken else [x["contract"] for x in broken], conditions=[], accepted=False, beside=[])
        # Two sources of a project can have a contract of the same name, for example an old copy, so the file stands beside it.
        row["sources"] = [dict(contract=contract_of(project, r["module"], spec), file=(path := file_of(r, spec)) and shown(path.resolve()), named=spec in r["named"], label=spec.removesuffix(".spec")) for spec in x.sources]
        names = " and ".join(dict.fromkeys(contract_of(project, r["module"], x["spec"]) for x in r["about"]))
        if empty:
            row["empty"] = EMPTY[empty].format(names)
        elif blocked:
            row["unsure"] = "there is an error outside of the theorems, so nothing is proved"
        if status == "false":
            row["counterexample"] = tried.get("counterexample", {}) | {"text": tried.get("text", ""), "needs": tried.get("needs", "")}
        if status == "proved":
            row["premises"] = {k: v for k, v in tried.items() if k in ("met", "text", "why")} or {"why": "there was no search"}
            if row["premises"].get("met") and any(c["about"] == "history" for c in conditions):
                row["premises"] = {"why": "the check of the example did not accept it"}
            row["conditions"] = conditions
            if row["conditions"]:
                # Nobody can take what no check has said.
                row |= {"status": "conditional", "accepted": r["name"] in accepted and all(c["about"] != "check" for c in conditions)}
        else:
            row["search"] = {k: v for k, v in tried.items() if k in ("milliseconds", "attempts", "effort", "why", "step")}
            if "effort" in tried:
                row["search"]["tactics"] = "compiled" if core.compiled else "interpreted"
        if status in ("open", "assumed"):
            # Nobody should work on a proof of a statement that does not mean what it seems to.
            row["afterwards"] = [c for c in conditions if c["about"] in ("code", "creation", "gain")]
        for x, a, _ in audits if found else ():
            path, _, report, spec = x
            if any(y["name"] == spec["name"] and y != spec for z in row_sources(r) if (y := known.get(z))):
                row["beside"].append(dict(package=str(path), contract=spec["name"]))
            # Two files can use the same name for different sources.
            same = next(y for y in a if (y["name"], y["module"]) == (r["name"], r["module"]))
            if not same.get("deployed") and not any(known.get((m, y["spec"].removesuffix(".spec"))) == spec for m in reached(project, r["module"]) for y in r["about"]):
                continue
            spoken.add(path)
            if row["status"] in ("proved", "conditional"):
                row["packages"].append(dict(package=str(path), contract=spec["name"], holds=bool(same.get("deployed")), why=report.get("late") or same.get("why")) | report)
        return row
    for r in theorems:
        try:
            rows.append(row_of(r))
        except (KeyError, IndexError, AttributeError, TypeError, ValueError):
            # The checks do not fail this way, so an answer is missing that the report itself needs.
            rows.append(bare(project.modules[r["module"]], r["name"], r["line"], status="conditional", premises={"why": "nothing was checked"},
                             conditions=[dict(about="check", says=f"{NOT_SHOWN}: the audit has answered every question about this theorem")]))
    for x in project.results:
        if x.late and not (more := list(undecided(x))):
            loose.append(dict(file=shown(x.path), line=1, message=f"not checked within {the_limit()}"))
        elif x.late:
            rows += more
    for path, _, _, spec in found:
        if path not in spoken and not late:
            raise core_property.of(core.Rejected("source", f"it is a package of {spec['name']}, and no theorem speaks about {spec['name']}"), path)
    for x in kept_.values():
        if x["invariants"] == "broken":
            y = x["counterexample"]
            x["counterexample"] = y | {"text": told(line_places(project, project.order[-1]), y["text"], y["contract"])}
    return sorted(rows, key=lambda r: (r["file"], r["line"])), loose, list(kept_.values())


def contract_of(project, module, spec):
    """The contract behind a specification that this module or one below it has imported, or the name of one that stands there without it."""
    return next((row["contract"] for name in reached(project, module) for row in read(project.modules[name].messages) if f"{row['name']}.spec" == spec), spec.removesuffix(".spec"))


def resting(r):
    """What a proof takes over from programs outside of the kernel."""
    many = [f"{len(x)} {one}{'s'[:len(x) > 1]} of {whose}" for x, one, whose in ((r["solvers"], "answer", "Z3 or cvc5"), (r["native"], "result", "compiled code")) if x]
    return f"rests on {' and '.join(many)}, which the kernel of Lean does not check. --json names them" if many else "is checked by the kernel of Lean alone"


def condition(begins, x):
    if x["about"] == "check":
        yield f"  {x['says']}. A check of the engine gave no answer, so this theorem does not count as proved. Please report it"
        return
    yield f"  {begins} {x['says']}{':' * bool(x.get('places'))}"
    yield from (f"    {y}" for y in x.get("places", ()))
    if x.get("helps"):
        yield f"    {x['helps']}"


def show(rows, loose, contracts=(), supplied=False):
    """The lines of the report. Names, comments and paths come from the files, so each line passes here, and none of them can make another one."""
    return map(visible, report_lines(rows, loose, contracts, supplied))


def report_lines(rows, loose, contracts, supplied):
    # An import that has failed is the reason for much of what follows.
    for p in loose:
        first, *more = p["message"].splitlines() or [""]
        yield f"{p['file']}, line {p['line']}: {first}"
        yield from more
    listed_fields = set()
    for r in rows:
        # Nobody should read only this line and believe more than is known.
        says = {"assumed": "rests on an axiom, so it is not proved", "conditional": f"proved only under the conditions below{', which --accept takes' if r['accepted'] else ''}",
                "error": f"a call breaks an invariant of {' and '.join(r['broken'])}, so nothing is proved" if r["broken"] else r.get("empty") or r.get("unsure") or "its statement has an error, so nothing was checked"}.get(r["status"], r["status"])
        yield f"{r['name']}: {says}, {r['file']}, line {r['line']}"
        for x in r["conditions"]:
            yield from condition("ACCEPTED" if r["accepted"] else "ONLY IF", x)
        # A comment can look like a line of the report.
        yield from (f"  | {x.strip()}" for x in (r["doc"] or "").splitlines())
        # What Lean has read of a statement with an error does not help.
        clear = (r["status"] != "error" or r["broken"] or "empty" in r) and "late" not in r
        yield from (f"    {x}" for x in r["statement"].splitlines() if clear)
        if clear and r.get("full"):
            yield "  In full, because the short text can be read in another way:"
            yield from (f"    {x}" for x in r["full"].splitlines())
        if r.get("by", "theorem") != "theorem":
            yield "  A command has made this theorem. It does not stand in the text" if r["by"] == "command" else "  It belongs to a declaration of another kind, such as an instance or a definition"
        for x in r["sources"] if clear else ():
            yield f"  {'speaks about' if x['named'] else 'its proof uses'} {x['contract']}{f' (here {x["label"]})' * (x['label'] != x['contract'])}{', ' * bool(x['file'])}{x['file'] or ''}"
        yield from (f"  its words include {x['name']}, a {'theorem' if x['says'] else 'definition'} of this project{' and not ' * bool(x['like'])}{x['like'] or ''}, {x['file']}" + (f", line {x['line']}" if x["line"] else "") + (f". It says: {' '.join(x['says'].split())}" if x["says"] else "") for x in r["uses"])
        yield from (f"  takes for granted: {x}" for x in r["granted"])
        yield from (f"  the proof keeps this in every history: {x}" for x in r["keeps"])
        for p in r["errors"]:
            first, *more = p["message"].splitlines()
            yield f"  line {p['line']}: {first}"
            yield from (f"    {x}" for x in more)
        for x in r["waits"]:
            yield f"  uses {x['name']}, which is open, {x['file']}, line {x['line']}"
        if r["status"] == "false":
            yield "  This history breaks it:"
            yield from (f"  {x}" for x in r["counterexample"]["text"].splitlines())
            if any(c["answers"] for c in r["counterexample"].get("calls", ())):
                yield f"    {r['counterexample']['needs']}"
        for x in r.get("afterwards", ()):
            yield from condition("Even with a proof it holds ONLY IF", x)
        if "late" in r:
            yield f"  {r['late']}"
        elif r["status"] == "open" and not r["errors"] and not r["waits"]:
            yield "  the proof has a sorry"
        if r["status"] in ("open", "assumed") and "effort" in (tried := r["search"]):
            yield f"  no counterexample among {tried['effort']}, which does not show that it is true"
            if tried.get("tactics") == "interpreted":
                yield f"  {SLOW}"
            if "step" in tried:
                yield f"  an induction over the calls stops at {tried['step']['method']}:"
                yield from (f"  {x}" for x in tried["step"]["text"].splitlines())
        elif r["status"] in ("open", "assumed") and "why" in tried:
            yield f"  no search for a counterexample: {tried['why']}"
        if r["status"] in ("proved", "conditional") and r["premises"].get("met"):
            yield "  It holds, for example, in this history:"
            yield from (f"  {x}" for x in r["premises"]["text"].splitlines())
        if r["together"]:
            yield f"  {TOGETHER}"
        for x in r["axioms"]:
            yield f"  {x['name']} is {x['why']}: {' '.join(x['statement'].split())}"
        if not r["about"] and clear:
            yield "  speaks about no specification of the project"
        for x in r["packages"]:
            if x["holds"]:
                yield f"  proved for the bytecode in {x['package']}"
                yield f"    creation code SHA-256 {x['creationSha256']}"
                fields = x.get("engraved")
                label = "runtime.hex" if fields else "runtime code"
                yield f"    {label}  SHA-256 {x['runtimeSha256']}"
                if fields and x["package"] not in listed_fields:
                    listed_fields.add(x["package"])
                    for loc in fields["places"]:
                        lo = loc["start"]
                        keys = "".join(f"[{k}]" for k in loc.get("keys", []))
                        yield f"    {loc['contract']}.{loc['field']}{keys} occupies bytes [{lo}, {lo + loc['length']})"
                for y in x["callees"]:
                    yield f"    together with {y['contract']}, creation code SHA-256 {y['creationSha256']}"
                for y in x["premises"]:
                    yield f"    assumes {y['assumption']} for every answer to {y['contract']} from {y['method']}: {y['condition']}"
                yield f"    its certificate {resting(x)}"
            else:
                yield f"  is not stated for {x['package']}: {x['why']}"
        for x in r["beside"]:
            yield f"  the package {x['package']} is of another source of {x['contract']}, so it says nothing about this theorem"
        if r["status"] in ("proved", "conditional"):
            yield f"  the theorem {resting(r)}"
    # Whether histories leave something out means nothing where nobody has seen one.
    seen = {(y["contract"], y["sourceSha256"]) for r in rows if r["status"] == "false" or r.get("premises", {}).get("met") for y in r["about"]}
    for x in contracts:
        same = [y["contract"] for y in contracts].count(x["contract"]) > 1
        what = x["contract"] + f", {' and '.join(x['files'])}" * (same and bool(x.get("files")))
        if x["invariants"] == "broken":
            yield ""
            yield f"{what}: these calls break an invariant of the source, so repair the source first. {NOT_KEPT}"
            yield from (f"  {y}" for y in x["counterexample"]["text"].splitlines())
        elif x["invariants"] == "shown" and (x["contract"], x["sourceSha256"]) in seen:
            yield f"{what}: the engine has shown that every call keeps the invariants, so the histories leave none out{f' before {x["replaced"]["method"]} replaces the code' if x.get('replaced') else ''}. This {resting(x)}"
    ready = {r["ready"]["name"]: r["ready"]["says"] for r in rows if r["ready"]}
    last = limits(rows, supplied) if rows else []
    if ready or last:
        yield ""
        yield from (f"{x} means: {' '.join(says.split())}" for x, says in ready.items())
        yield from last


def limits(rows, supplied=False):
    """What the reader has to know about all of these theorems."""
    reached = [x for r in rows for x in r["packages"] if x["holds"]]
    if not reached:
        supplied = supplied or any(r["packages"] or r.get("beside") for r in rows)
        return [UNBOUND if supplied else ALONE] if any(not r["together"] for r in rows) else []
    clocks = {x["clock"] for x in reached} - {None}
    return [DEPLOYED, *[core_property.TIMED.format(n) for n in sorted(clocks)], *[ASSUMED] * any(x["premises"] for x in reached),
            *dict.fromkeys(y["condition"] for x in reached for y in x["deployment"]),
            *dict.fromkeys(x["engraved"]["meaning"] for x in reached if x.get("engraved"))]


def main(argv=None, command=None):
    """`command` is the name of the installed command that runs this program for a user."""
    # A later invocation in the same process must get its own time budget,
    # including when this command exits early or an inner check times out.
    global minutes
    previous = core.deadline, core.core_stop.late, minutes
    try:
        core.deadline, core.core_stop.late = None, False
        return _main(argv, command)
    finally:
        core.deadline, core.core_stop.late, minutes = previous


def _main(argv, command):
    name = command or "core_theorem"
    parser = argparse.ArgumentParser(prog=command and f"{command} theorem", description=__doc__ if command is None else ABOUT,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("project", type=Path, nargs="*", default=[Path(".")], help="a folder, or files of Lean (default: this folder)")
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--package", type=Path, action="append", default=[], help="state the theorems for this package too. Can be given several times, "
                        "also for the contracts that another one relies on")
    parser.add_argument("--block-gas-limit", type=int, default=core.BLOCK, metavar="N", help="default: %(default)s")
    parser.add_argument("--clock", type=int, metavar="N", help="assume block times below 2^N, as the package was built")
    parser.add_argument("--search", type=int, metavar="SECONDS", default=20, help="how long to look for a counterexample to each theorem without a proof, 0 for not at all (default: %(default)s)")
    parser.add_argument("--jobs", type=int, metavar="N", help="how many files to compile, and how many searches to run, at the same time (default: a file for each 4 processors and 4 GB of memory, up to 4, and a search on each processor. Only those count that this process may use)")
    parser.add_argument("--minutes", type=float, metavar="N", default=10, help="how long the whole run may take. The report says what was not done by then, and what was done is kept for the next run. "
                        "The first build of the engine does not count (default: %(default)s)")
    parser.add_argument("--accept", action="append", default=[], metavar="NAME", help="take the conditions under which this theorem is proved. The report repeats them. Can be given several times")
    parser.add_argument("--memory", type=float, metavar="GB", help="how much memory each run of Lean may use (default: what is free, but at least three quarters of the whole, shared by those that run at the same time)")
    parser.add_argument("--tactics", choices=("compiled", "interpreted"), default="compiled", help="default: %(default)s")
    args = parser.parse_args(argv)
    if args.clock is not None and not args.package:
        parser.error("--clock belongs to a --package")
    if args.jobs is not None and args.jobs < 1:
        parser.error("--jobs is a positive number")
    if args.search < 0:
        parser.error("--search is a number of seconds, or 0")
    if not 0 < args.minutes < math.inf:
        parser.error("--minutes is a positive number")
    core.limits(parser, args)
    core.present(parser, packages=args.package)
    for path in args.project:
        if not path.exists():
            parser.error(f"no such file or folder: {path}")
    try:
        projects = find(args.project)
    except Unusable as exc:
        parser.error(visible(str(exc)))
    core.core_solvers.find()
    make = command is not None
    core.memory = args.memory
    core.built(name, *(core.core_native.ROOTS if make else ROOTS), make=make)
    core.tactics(args.tactics, name, make)
    if core.compiled:
        core.core_native.program("core_theorem")    # a part of the engine too
    global minutes
    minutes = args.minutes
    core.deadline = monotonic() + 60 * minutes
    rows, loose, contracts = [], [], []
    try:
        with watched():
            for x in projects:
                more = check(x, args.package, args.block_gas_limit, args.clock, args.jobs, args.search, args.accept)
                rows, loose, contracts = rows + more[0], loose + more[1], contracts + more[2]
        if absent := [x for x in args.accept if all(r["name"] != x for r in rows)]:
            raise RuntimeError(f"--accept {absent[0]}: there is no theorem of this name")
    except core.Rejected as exc:
        path = getattr(exc, "package", None)
        if args.json:
            say(as_json(core.refusal(exc) | ({"package": str(path)} if path else {})))
        elif path is None:
            say(str(exc))
        else:
            say("\n".join([*core.text().rejection(exc), f"Nothing is stated about the bytecode in {path}"]))
        return 3
    except (OSError, RuntimeError, ValueError, core.core_stop.Late) as exc:
        say(f"{name}: {exc or f'{the_limit()} was reached before anything could be said'}", sys.stderr)
        return 1
    reached = bool(rows) and not loose and all(x["holds"] for r in rows for x in r["packages"])
    statuses = {"accepted" if r["status"] == "conditional" and r["accepted"] else r["status"] for r in rows}
    worst = next((x for x in ("false", "error", "assumed", "open", "conditional", "accepted") if x in statuses), "proved" if reached and statuses == {"proved"} else "open")
    status = "open" if worst == "assumed" or not reached and worst in ("conditional", "accepted") else worst
    if args.json:
        say(as_json({"schema": "hence.core.theorems.v1", "status": status, "theorems": rows, "errors": loose, "contracts": contracts,
                          "tactics": "compiled" if core.compiled else "interpreted", "time": {"minutes": minutes, "over": core.core_stop.late}, "limits": " ".join(limits(rows, args.package))}, indent=1))
    else:
        say("\n".join(show(rows, loose, contracts, args.package)) or "there is no theorem in these files")
        if core.core_stop.late:
            say(f"\nT{the_limit()[1:]} was reached. What was finished is kept, and the same command goes on from there. --minutes N gives it more time" +
                  ". A file of Lean that was not finished starts again from its beginning, so more time is what it needs, or its theorems in several files" * any("late" in r for r in rows))
    return {"proved": 0, "accepted": 0, "conditional": 4}.get(status, 3)


if __name__ == "__main__":
    raise SystemExit(main())

#!/usr/bin/env python3
"""The page docs/messages.md against the engine.

Each heading of the page is a message, and the block below it is a small source that gives it, written as a change: a line with -
stands only in the wrong source and one with + only in the repaired one. A line `@@ NAME.hence @@` begins another file. The test
gives both sources to the reader and the compiler. The wrong one has to get exactly this message, where … stands for any text, and
the repaired one has to compile. A block in a hidden comment <!-- case: ... --> is tested too. There «5|x%|, » means
x1, x2, x3, x4, x5, and a ∎ ends the file without a new line.

The messages in the tables have no source. Each has to be a part of a text in the engine, where … stands for what is filled in.

In the other direction every message that the reader, the compiler or a command can raise has to be on the page, or in UNSEEN with
the reason why no author gets it.

    test_core_messages.py [--jobs N] [--missing]"""
import argparse
import ast
from dataclasses import dataclass
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "scripts"), str(ROOT / "untrusted")]
import core_quick

PAGE = ROOT / "docs/messages.md"
HOLE = "\0"
LEAN = [f"Hence/Core/Spec/{x}.lean" for x in ("Parse", "Resolve", "Source", "Import", "Assume")]
PYTHON = [*(f"backend/core/{x}.py" for x in ("cfg", "choose", "codegen", "ir", "kept", "layout", "nat", "opt", "placement", "solve", "stock", "texts", "upgrade")),
          "scripts/core.py", "scripts/core_property.py", "scripts/hence.py", "scripts/core_solvers.py", "scripts/core_explain.py"]


def literals(text):
    """The strings in a Lean file with their lines. What is filled in is a HOLE."""
    out, i, n = [], 0, len(text)

    def string(i, holes):
        """The content of the string whose text begins at i, and where it ends."""
        said = ""
        while text[i] != '"':
            if text[i] == "\\":
                if text[i + 1] == "\n":
                    i += 2
                    while text[i].isspace():
                        i += 1
                    continue
                said += {"n": "\n", "t": "\t"}.get(text[i + 1], text[i + 1])
                i += 2
            elif holes and text[i] == "{":
                said, i = said + HOLE, code(i + 1, True)
            else:
                said, i = said + text[i], i + 1
        return said, i + 1

    def code(i, inside=False):
        """Reads Lean from i on, up to the brace that ends a hole if it is `inside` of one."""
        depth = 0
        while i < n:
            if text.startswith("--", i) and not inside:
                i = text.find("\n", i) % (n + 1)
            elif text.startswith("/-", i):
                i = text.index("-/", i) + 2
            elif m := re.compile(r"'(?:\\.|[^\\'])'").match(text, i):
                i = m.end()
            elif text[i] == '"':
                line = text.count("\n", 0, i) + 1
                said, i = string(i + 1, text[i - 2:i] in ("s!", "m!", "f!"))
                out.append((line, said))
            elif inside and text[i] == "}" and depth == 0:
                return i + 1
            else:
                depth += (text[i] == "{") - (text[i] == "}")
                i += 1
        return i

    code(0)
    return out


def raised(text, everything=False):
    """The texts in the errors of a Python file with their lines, or all its texts."""
    out = []

    def texts(e):
        """Every text that this expression can be."""
        if isinstance(e, ast.Constant):
            return [e.value] if isinstance(e.value, str) else [HOLE]
        if isinstance(e, ast.JoinedStr):
            found = [""]
            for part in e.values:
                more = texts(part) if isinstance(part, ast.Constant) or isinstance(part.value, (ast.IfExp, ast.JoinedStr, ast.Constant)) else [HOLE]
                found = [a + b for a in found for b in more]
            return found
        if isinstance(e, ast.FormattedValue):
            return texts(e.value)
        if isinstance(e, ast.BinOp) and isinstance(e.op, ast.Add):
            return [a + b for a in texts(e.left) for b in texts(e.right)]
        if isinstance(e, ast.IfExp):
            return texts(e.body) + texts(e.orelse)
        return [HOLE]

    if everything:
        return [(e.lineno, x) for e in ast.walk(ast.parse(text)) if isinstance(e, (ast.Constant, ast.JoinedStr, ast.BinOp)) for x in texts(e)]
    for node in ast.walk(ast.parse(text)):
        call = node.exc if isinstance(node, ast.Raise) else node
        if not isinstance(call, ast.Call):
            continue
        name = call.func.attr if isinstance(call.func, ast.Attribute) else getattr(call.func, "id", "")
        if name in ("Rejected", "needed"):
            args = call.args[1:2]
        elif name in ("IRError", "TooLong", "Unbounded", "Shape", "error", "RuntimeError", "ValueError", "FileExistsError", "SystemExit", "Spill"):
            args = call.args[:1]
        else:
            continue
        for a in args:
            out += [(call.lineno, t) for t in texts(a) if re.search("[a-z]", t.replace(HOLE, ""))]
    return out


# Messages that no author gets, by the reason.
UNSEEN = {text: reason for reason, texts in {
    "another limit of the reader comes first": [
        "too many files", "transitions are nested too deeply", "an expression that is nested too deeply",
        "the versions of … have no first one"],
    "the reader has read these forms already, so its next part cannot meet them": [
        "unknown operator …", "expected a return", "misplaced return", "one type for several values",
        "name the chosen number with let first"],
    "the compiler gets only what the reader accepts, and the reader refuses this": [
        "strings are supported in state, arguments and results of methods only", "ABI type … is not supported by the stock lowering",
        "unknown step …", "line …: … never returns", "line …: one arm of a branch ends inside an inlined transition",
        "a number is used as a string", "a string is used as a number", "…a string can only be replaced as a whole",
        "…a transition returns strings of several sizes", "the unknown does not matter", "no call that gets here has a solution",
        "event …: an indexed array is not supported", "unsupported ABI type …", "dynamic arguments of … are not supported",
        "function … is recursive", "recursive functions are not supported"],
    "only a program in the form hence-core-ir/1 can have this mistake": [
        "line …: unexpected …", "line …: expected …, got …", "line …: literal exceeds a word", "line …: unknown operation …",
        "…, line …: …", "…: a block falls off its end", "expected hence-core-ir/1", "expected hence-core-spec/1"],
    "one part of the compiler has given another one something wrong, so this is a mistake of ours": [
        "line …: arrays must be declared outside loops", "line …: a shared function cannot hold arrays", "line …: cannot compile …",
        "line …: no creation code for …", "… creates …, which is not in the library", "constructor needs more scratch memory than reserved",
        "field ….… does not fit", "duplicate tag …", "the bank of … is not aligned", "direct storage intervals overlap",
        "a direct slot sets the forced bit", "cannot evaluate …", "…: return inside a loop of a function",
        "…: a nested conditional returns on only some paths", "no annotation for …",
        "the options left nothing out, although such a run may not end with a theorem"],
    "the reader has checked what it says here": ["internal error, the property is not well formed"],
    "`hence theorem` looks for the name first, and lists the names that the file has": ["line 1: no contract …"],
    "the driver has compared the package of the old version with its source before": [
        "the package of the old version has a table … that its source does not have", "an upgrade of packed storage is not supported yet",
        "… replaces …, whose package is missing", "the package of the old version has no place for …"],
    "the compiler names a slot by its entry, and only hints from elsewhere name it by the way that leads to it": [
        "all mappings of a contract hash the key and the slot in the same order, key-slot or slot-key"],
    "the new fields would need more than 2^160 places": ["no storage is left for the new fields"],
}.items() for text in texts}


def stated():
    """Every message that the reader, the compiler or a command can raise: its file, its line and its text with a HOLE for what is
    filled in."""
    for name in LEAN:
        for line, said in literals((ROOT / name).read_text()):
            if " " in said.strip():
                yield name, line, said
    for name in PYTHON:
        for line, said in raised((ROOT / name).read_text()):
            yield name, line, said


def written():
    """All texts of the engine, for the tables of the page."""
    for path in sorted((ROOT / "Hence/Core").rglob("*.lean")):
        yield from (said for _, said in literals(path.read_text()))
    for name in PYTHON:
        yield from (said for _, said in raised((ROOT / name).read_text(), everything=True))
    yield (ROOT / "npm/hence.cjs").read_text()


@dataclass
class Case:
    """A wrong source and a repaired one, each as the files of a folder. A.hence is the source."""
    message: str
    line: int
    wrong: dict
    right: dict
    repaired: bool


def spread(text):
    return re.sub(r"«(\d+)\|(.*?)\|(.*?)»", lambda m: m[3].replace("\\n", "\n").join(m[2].replace("%", str(i + 1)) for i in range(int(m[1]))), text, flags=re.S).replace("∎\n", "")


def code(cell):
    """The text of a piece of code in Markdown."""
    return re.fullmatch(r"(`+) ?(.*?) ?\1", cell, re.S)[2]


def cases(page):
    """The messages with a source."""
    out = []
    for m in re.finditer(r"^### (`[^\n]*`)\n(.*?)(?=^##|\Z)", page, re.M | re.S):
        line = page.count("\n", 0, m.start()) + 1
        block = re.search(r"^(?:```diff|<!-- case:)\n(.*?)^(?:```|-->)$", m[2], re.M | re.S)
        if not block or not re.search(r"^[A-Za-z`]", m[2], re.M):
            raise SystemExit(f"{PAGE.name}:{line}: a message needs a sentence and a source")
        file, case = "A.hence", Case(code(m[1]), line, {}, {}, re.search(r"^[-+]", block[1], re.M) is not None)
        for row in block[1].split("\n")[:-1]:
            if other := re.fullmatch(r"@@ (\S+) @@", row):
                file = other[1]
                continue
            if row[:1] not in ("-", "+", " ", ""):
                raise SystemExit(f"{PAGE.name}:{line}: a line begins with two spaces, - or +")
            for mark, files in ("-", case.wrong), ("+", case.right):
                if row[:1] in (mark, " ", ""):
                    files[file] = files.get(file, "") + row[2:] + "\n"
        for files in case.wrong, case.right:
            files.update({name: spread(text) for name, text in files.items()})
        out.append(case)
    return out


def rows(page):
    """The messages in the tables with their lines."""
    inside = False
    for n, line in enumerate(page.split("\n"), 1):
        inside = line.startswith("| Message |") or inside and line.startswith("|")
        if inside and line.startswith("| `"):
            yield n, code(line[2:].split(" | ")[0])


def played(found, jobs):
    """For each case what the command says about the wrong source and about the repaired one."""
    with TemporaryDirectory(prefix="hence-messages-") as tmp:
        paths = []
        for i, c in enumerate(found):
            for side, files in ("wrong", c.wrong), ("right", c.right):
                folder = Path(tmp).resolve() / f"{i}" / side
                folder.mkdir(parents=True)
                for name, text in files.items():
                    (folder / name).write_text(text)
                paths.append(folder / "A.hence")
        # The repaired source says what the file is for.
        about = {p for pair in zip(paths[::2], paths[1::2]) if core_quick.states(pair[1]) for p in pair}
        # A message about a missing package needs a build without it.
        alone = {p for p, c in zip(paths[::2], found) if "so its package is needed" in c.message}
        said = core_quick.outcomes(paths, jobs, about, alone)
        return [(said[a], said[b]) for a, b in zip(paths[::2], paths[1::2])]


def shown(expected, said):
    """Whether the message is the expected one, where … stands for any text."""
    return re.fullmatch(".*".join(map(re.escape, expected.split("…"))), said, re.S) is not None


def message(said):
    """The message without the reason and the place."""
    lines = said.split("\n")
    return re.sub(r"^(?:\S+: )?line \d+: ", "", "\n".join(x[4:] for x in lines[1:] if x.startswith("    ")), flags=re.M)


def flat(text):
    """A text of the engine in one line, with … for everything that is filled in."""
    return " ".join(re.sub(r"\$?\{[^{}\n]*\}", HOLE, text).replace(HOLE, "…").split())


def explained(said, headings, table):
    """Whether the page has this message or a longer one with it."""
    said = re.sub(r"^(?:…: )?(?:line \S+: )?", "", flat(said))
    if any(h.endswith("…") and h.startswith(said.split("…")[0]) for h in headings):
        return True
    rx = re.compile(".*?".join(map(re.escape, said.split("…"))), re.S)
    return any(rx.search(h) for h in headings) or any(r in said or said in r for r in table)


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--missing", action="store_true", help="only list the messages that are not on the page")
    args = parser.parse_args()
    page = PAGE.read_text()
    found, table = cases(page), dict((r, n) for n, r in rows(page))
    faults = []
    for c, (wrong, right) in zip(found, played(found, args.jobs) if not args.missing else ()):
        if wrong is None or not shown(c.message, message(wrong)):
            faults.append(f"{PAGE.name}:{c.line}: {c.message}\n    the wrong source says: {wrong and message(wrong) or 'nothing, it compiles'}")
        if c.repaired and right is not None:
            faults.append(f"{PAGE.name}:{c.line}: {c.message}\n    the repaired source is refused: {message(right)}")
    texts = {flat(x) for x in written()}
    faults += [f"{PAGE.name}:{n}: the engine has no text with: {r}" for r, n in table.items() if not any(r in x for x in texts)]
    headings, unseen = [c.message for c in found], set()
    for name, line, said in sorted(set(stated())):
        short = flat(said)
        if short in UNSEEN:
            unseen.add(short)
        elif not explained(said, headings, table):
            faults.append(f"{name}:{line}: not on the page: {short}")
    faults += [f"UNSEEN has a text that the engine has not: {x}" for x in UNSEEN if x not in unseen]
    print("\n".join(faults))
    print(f"{len(found)} messages with a source, {len(table)} in tables, {len(UNSEEN)} that no author gets, {len(faults)} faults")
    return bool(faults)


if __name__ == "__main__":
    sys.exit(main())

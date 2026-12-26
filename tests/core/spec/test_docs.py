#!/usr/bin/env python3
"""Every example and every reference to the meaning in the documentation.

The word behind `hence` at an example says what is true of it:

    hence             a complete source. The reader and the compiler accept it
    hence verified    the same, and the engine proves it. A file of properties: `hence prove` proves them
    hence refused     a complete source. The reader or the compiler refuses it with the message in the `text` block below
    hence open        a complete source. The build ends without a certificate, and its report has the lines of the `text` block below
    hence part        declarations, statements, lines of an `abi` section or an expression. The parser accepts them in their place.
                      It does not look at imports

An example can import another one from the same page, by the name of its contract, or a source of the repository.
In a `text` block, `…` stands for any text, and a line that begins with `Rejected` is not compared.

Every section of a page in docs/reference that begins with ## ends with a line such as

    Meaning: [Expr.eval](../../Hence/Core/Spec/Meaning.lean)

and each of these names has to be declared in the file. The tables of words in docs/reference/index.md are those of the
parser. The section of a page that has none names the reason instead,
with the words "Meaning: none, ".

    test_docs.py [--page TEXT]                        reader, parser, compiler and names, in about a minute
    test_docs.py --build [--part K/N] [--page TEXT]   the proofs of all examples with `verified` and `open`"""
import argparse, json, re, subprocess, sys, tempfile, time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from backend.core import codegen, stock

KINDS = {"", "verified", "refused", "open", "part"}
# Where a part of a source can stand.
PLACES = {"file": "{}", "declarations": "contract Part {{ {} }}", "statements": "contract Part {{ external part() {{ {} }} }}",
          "expression": "contract Part {{ function part() = {} }}", "abi": "contract Part {{ abi {{ {} }} }}", "interface": "interface Part {{ {} }}"}
FENCE = re.compile(r"^( *)```hence(?: +(\w+))?\n(.*?)^ *```\n(?:\s*^ *```text\n(.*?)^ *```\n)?", re.S | re.M)
MEANING = re.compile(r"^Meaning: (.*?)(?:\n\n|\Z)", re.S | re.M)
LINK = re.compile(r"\[`((?!\w+\.lean`)[\w.']+)`\]\(([^)#]+\.lean)\)")


class Example:
    def __init__(self, page, line, kind, text, said):
        self.page, self.line, self.kind, self.text, self.said = page, line, kind or "", text, said
        names = re.findall(r"^(?:contract|property) (\w+)", text, re.M)
        self.name = names[-1] if names else None
        self.imports = re.findall(r'^import "([^"]+)"', text, re.M)

    def __str__(self):
        return f"{self.page.relative_to(ROOT)}, line {self.line}" + (f", {self.name}" if self.name else "")

    @property
    def property(self):
        return bool(re.search(r"^property ", self.text, re.M))


def pages(only=""):
    found = [ROOT / "README.md", ROOT / "npm/README.md", *sorted((ROOT / "docs").rglob("*.md"))]
    return [p for p in found if only in str(p.relative_to(ROOT))]


def examples(page):
    text = page.read_text()
    for m in FENCE.finditer(text):
        body = "".join(line[len(m[1]):] if line.startswith(m[1]) else line for line in m[3].splitlines(True))
        yield Example(page, text[:m.start()].count("\n") + 1, m[2], body, m[4])


def sources():
    """The sources of the repository by path."""
    return {str(file.relative_to(ROOT)): file.read_text() for top in ("examples", "tests/core") for file in sorted((ROOT / top).rglob("*.hence"))}


def stored(name, texts):
    """The source of the repository that an import means. Copies of one text count as one."""
    end = "/" + re.sub(r"^(\.\./)+", "", name)
    found = {text for path, text in texts.items() if path.endswith(end) and re.search(r"^(contract|interface) ", text, re.M)}
    return found.pop() if len(found) == 1 else None


def place(folder, example, page, texts):
    """The files of an example and of everything it imports. The first one is the example. It stands two folders
    deep, because an import can begin with `../../`."""
    main = folder / "examples/one/two" / f"{example.name}.hence"
    known = {f"{e.name}.hence": e.text for e in page if e.name and e.kind in ("", "verified")}
    todo, done = [(main, example.text)], set()
    while todo:
        file, text = todo.pop()
        if file in done:
            continue
        done.add(file)
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(text)
        for name in re.findall(r'^import "([^"]+)"', text, re.M):
            other = known.get(name) or stored(name, texts)
            if other is not None:
                todo.append(((file.parent / name).resolve(), other))
    return main


def lean(*args):
    return subprocess.run(["lake", "env", "lean", "--run", *map(str, args)], cwd=ROOT, capture_output=True, text=True)


def fits(expected, got):
    """The lines of a `text` block that the program did not print."""
    rows = [row.strip() for row in expected.splitlines() if row.strip() and not row.startswith("Rejected")]
    flat = " ".join(got.split())
    return [row for row in rows if not re.search(".*".join(re.escape(" ".join(x.split())) for x in row.split("…")), flat)]


def meanings(page):
    """Sections without a place in Lean, and names that the files do not have."""
    text = re.sub(r"^ *```.*?^ *```\n", lambda m: "\n" * m[0].count("\n"), page.read_text(), flags=re.S | re.M)
    if page.parent.name == "reference" and page.name != "index.md":
        for part in re.split(r"^(?=## )", text, flags=re.M)[1:]:
            title, said = part.split("\n", 1)[0][3:], MEANING.findall(part)
            if not said:
                yield f"{page.relative_to(ROOT)}: the section \"{title}\" does not name its meaning"
            elif not LINK.search(said[-1]) and not said[-1].startswith("none, "):
                yield f"{page.relative_to(ROOT)}: the section \"{title}\" names no declaration and no reason"
    for name, target in LINK.findall(text):
        file = (page.parent / target).resolve()
        if not file.is_file():
            yield f"{page.relative_to(ROOT)}: {target} does not exist"
        elif not declared(name, file.read_text()):
            yield f"{page.relative_to(ROOT)}: {target} does not declare {name}"


def words(page):
    """The two tables of words in docs/reference/index.md against the parser."""
    code = (ROOT / "Hence/Core/Spec/Parse.lean").read_text()
    kept = set(re.findall(r'"(\w+)"', re.search(r"def reserved : List String :=\s*\[(.*?)\]", code, re.S)[1]))
    # Words that the parser asks for, that begin a declaration, or that stand in a list of its own.
    known = set(re.findall(r'(?:accept|expect|sees|acceptWord) "([a-z]\w*)"', code)) | set(re.findall(r'^  \| "([a-z]\w*)" =>', code, re.M))
    for row in re.findall(r'\[((?:"[a-z]\w*",?\s*)+)\]', code):
        known |= set(re.findall(r'"([a-z]\w*)"', row))
    # Not a word of the language. The parser says so to those who write it.
    known -= {"guard"}
    said = [set(re.findall(r"`(\w+)\(?`", " ".join(row.split("|")[1] for row in table.splitlines()[2:])))
            for table in re.findall(r"^\| Word \|.*?(?=\n\n)", page.read_text(), re.S | re.M)]
    if len(said) != 2:
        yield f"{page.relative_to(ROOT)}: expected two tables of words"
    else:
        for name, have, want in (("reserved", said[0], kept), ("other", said[1], known - kept)):
            if have != want:
                yield f"{page.relative_to(ROOT)}: the {name} words that only the page or only the parser has: {sorted(have ^ want)}"


def declared(name, text):
    """`Expr.eval` is a definition, or `Expr` is a type with the constructor or field `eval`."""
    text = re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)
    word = r"(?:def|theorem|abbrev|structure|inductive|class) "
    short = name.split(".")[-1]
    if re.search(rf"\b{word}(?:[\w.]+\.)?{re.escape(name)}(?![\w.'])", text):
        return True
    owner = name.rsplit(".", 1)[0] if "." in name else None
    if owner is None:
        return False
    if re.search(rf"^namespace (?:[\w.]+\.)?{re.escape(owner)}$.*?\b{word}{re.escape(short)}(?![\w.'])", text, re.S | re.M):
        return True
    m = re.search(rf"\b(?:inductive|structure) (?:[\w.]+\.)?{re.escape(owner)}(?![\w.'])(.*?)(?=^\S|\Z)", text, re.S | re.M)
    return bool(m and re.search(rf"\| [^:\n]*\b{re.escape(short)}(?![\w'])|^  {re.escape(short)}(?: \w+)* :", m[1], re.M))


def read(found, texts, folder):
    """Every example against the parser, the reader and the compiler."""
    parts = [e for e in found if e.kind == "part"]
    if parts:
        file = folder / "parts.jsonl"
        file.write_text("".join(json.dumps([form.format(re.sub(r'^import "[^"]+"\n', "", e.text, flags=re.M)) for form in PLACES.values()]) + "\n" for e in parts))
        run = lean("tests/core/spec/docs.lean", file)
        rows = [json.loads(row) for row in run.stdout.splitlines()] if run.returncode == 0 else []
        if len(rows) != len(parts):
            raise SystemExit(f"read {len(rows)} of {len(parts)} parts: {(run.stdout + run.stderr)[-500:]}")
        for e, row in zip(parts, rows):
            if None not in row:
                yield f"{e}\n" + "\n".join(f"    as {where}: {why}" for where, why in zip(PLACES, row))
    whole = [e for e in found if e.kind != "part"]
    for e in [e for e in whole if not e.name]:
        yield f"{e}: no contract and no property in it. Is it a part?"
    whole = [e for e in whole if e.name]
    files = [place(folder / str(k), e, [x for x in found if x.page == e.page], texts) for k, e in enumerate(whole)]
    claims = {f for e, f in zip(whole, files) if e.property}
    said = {}
    for flag, some in (("--check", [f for f in files if f not in claims]), ("--properties", sorted(claims))):
        for f in some if flag == "--properties" else [None] * bool(some):
            run = lean("scripts/core_spec.lean", flag, *(some if f is None else [f]))
            if f is not None:
                said[f] = None if run.returncode == 0 else run.stderr
                continue
            for row in run.stdout.splitlines():
                name, _, why = row[4:].partition(".hence: ")
                said[Path(name + ".hence") if why else Path(name)] = why if row.startswith("no") else None
    for e, f in zip(whole, files):
        if f not in said:
            yield f"{e}: the reader says nothing about it"
            continue
        why = said[f]
        if why is None and not e.property and "upgrade from" not in e.text:
            run = lean("scripts/core_spec.lean", f)
            try:
                codegen.compile(stock.lower(json.loads(run.stdout))[0], codegen.Options(packing=False))
            except Exception as error:
                why = f"{type(error).__name__}: {error}"
        if e.kind == "refused":
            if why is None:
                yield f"{e}: should be refused, but nobody refuses it"
            elif not e.said:
                yield f"{e}: the message is missing below it: {why}"
            else:
                yield from (f"{e}\n    the page says: {row}\n    the program says: {why}" for row in fits(e.said, why))
        elif why is not None:
            yield f"{e}: {why}"


def prove(e, page, texts, folder):
    """Build an example, and before it the packages that it needs."""
    file = place(folder, e, page, texts)
    if e.property:
        run = subprocess.run([sys.executable, "-B", "scripts/core_property.py", file], cwd=ROOT, capture_output=True, text=True)
    else:
        callees = []
        for name in re.findall(r"\b(?:upgrade from|certified) (\w+)", e.text):
            other = next(f for f in file.parent.glob("*.hence") if re.search(rf"^contract {name}\b", f.read_text(), re.M))
            callees += ["--callee", other, folder / f"{name}.package"]
            subprocess.run([sys.executable, "-B", "scripts/core.py", "build", other, folder / f"{name}.package"], cwd=ROOT, capture_output=True, text=True)
        run = subprocess.run([sys.executable, "-B", "scripts/core.py", "build", file, folder / "package", *callees], cwd=ROOT, capture_output=True, text=True)
    said = run.stdout + run.stderr
    if e.kind == "verified" and run.returncode:
        yield f"{e}: {said[-1500:]}"
    if e.kind == "open":
        if not run.returncode:
            yield f"{e}: should stay open, but it is proved"
        else:
            yield from (f"{e}\n    the page says: {row}\n    the program says: {said[-1500:]}" for row in fits(e.said or "…", said))


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--page", default="", help="only pages with TEXT in their path")
    parser.add_argument("--build", action="store_true", help="run the proofs")
    parser.add_argument("--part", default="1/1", help="the K-th of N parts of the proofs")
    args = parser.parse_args()
    chosen, texts, failures = pages(args.page), sources(), []
    found = [e for page in chosen for e in examples(page)]
    for e in [e for e in found if e.kind not in KINDS]:
        failures.append(f"{e}: unknown word {e.kind} behind hence")
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        if args.build:
            k, n = map(int, args.part.split("/"))
            todo = [e for e in found if e.kind in ("verified", "open")][k - 1::n]
            for i, e in enumerate(todo):
                start, before = time.time(), len(failures)
                failures += prove(e, [x for x in found if x.page == e.page], texts, tmp / str(i))
                print(f"{'FAIL' if len(failures) > before else 'ok'}  {time.time() - start:.0f} s  {e}", flush=True)
            count = f"{len(todo)} proofs"
        else:
            failures += [why for page in chosen for why in meanings(page)]
            failures += [why for page in chosen if page.match("reference/index.md") for why in words(page)]
            failures += read([e for e in found if e.kind in KINDS], texts, tmp)
            count = ", ".join(f"{sum(e.kind == kind for e in found)} {kind or 'compiled'}" for kind in ("", "verified", "refused", "open", "part"))
            count += f", {sum(len(LINK.findall(page.read_text())) for page in chosen)} names in Lean"
    for f in failures:
        print("FAIL", f)
    print(f"{len(chosen)} pages: {count}, {len(failures)} failures")
    return bool(failures)


if __name__ == "__main__":
    sys.exit(main())

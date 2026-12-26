#!/usr/bin/env python3
"""The reference in docs/reference against the meaning in Lean and the words of the grammar.

Every section that begins with ## ends with a line such as

    Meaning: [`Expr.eval`](../../Hence/Core/Spec/Meaning.lean)

and each of these names has to be declared in the file, on every page of the documentation. A section of the reference
without such a place gives the reason instead, with the words "Meaning: none". The tables of words in
docs/reference/index.md are those of the grammar, and docs/words.md has them all. scripts/test_core_docs.py runs the examples.

    test_reference.py"""
import re, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
MEANING = re.compile(r"^Meaning: (.*?)(?:\n\n|\Z)", re.S | re.M)
LINK = re.compile(r"\[`((?!\w+\.lean`)[\w.']+)`\]\(([^)#]+\.lean)\)")


def meanings(page):
    """Sections without a place in Lean, and names that the files do not have."""
    text = re.sub(r"^ *```.*?^ *```\n", lambda m: "\n" * m[0].count("\n"), page.read_text(), flags=re.S | re.M)
    if page.parent.name == "reference" and page.name != "index.md":
        for part in re.split(r"^(?=## )", text, flags=re.M)[1:]:
            title, said = part.split("\n", 1)[0][3:], MEANING.findall(part)
            if not said:
                yield f"{page.relative_to(ROOT)}: the section \"{title}\" does not name its meaning"
            elif not LINK.search(said[-1]) and not said[-1].startswith("none"):
                yield f"{page.relative_to(ROOT)}: the section \"{title}\" names no declaration and no reason"
    for name, target in LINK.findall(text):
        file = (page.parent / target).resolve()
        if not file.is_file():
            yield f"{page.relative_to(ROOT)}: {target} does not exist"
        elif not declared(name, file.read_text()):
            yield f"{page.relative_to(ROOT)}: {target} does not declare {name}"


def words(page):
    """The two tables of words in docs/reference/index.md against the grammar, which test_language.py compares with the parser."""
    grammar = re.sub(r"//[^\n]*", "", (ROOT / "docs/reference/hence.ebnf").read_text())
    kept = set(re.findall(r'"(\w+)"', re.search(r"^reserved .*?\.$", grammar, re.S | re.M)[0]))
    known = set(re.findall(r'"([a-z]\w+)"', grammar))
    said = [set(re.findall(r"`(\w+)\(?`", " ".join(row.split("|")[1] for row in table.splitlines()[2:])))
            for table in re.findall(r"^\| Word \|.*?(?=\n\n)", page.read_text(), re.S | re.M)]
    if len(said) != 2:
        yield f"{page.relative_to(ROOT)}: expected two tables of words"
    else:
        for name, have, want in (("reserved", said[0], kept), ("other", said[1], known - kept)):
            if have != want:
                yield f"{page.relative_to(ROOT)}: the {name} words that only the page or only the grammar has: {sorted(have ^ want)}"


def index(page):
    """The index has every word of the grammar, and its rows are in the order of the alphabet."""
    first = [row.split(" | ")[0][2:] for row in page.read_text().split("\n") if row.startswith("| ")][2:]
    kept = set(re.findall(r'"(\w+)"', re.search(r"^reserved .*?\.$", (ROOT / "docs/reference/hence.ebnf").read_text(), re.S | re.M)[0]))
    for word in sorted(kept - set(re.findall(r"`(\w+)`", " ".join(first)))):
        yield f"{page.relative_to(ROOT)}: no row for {word}"
    plain = [row.replace("`", "").replace("\\", "").lower() for row in first]
    for a, b in zip(plain, plain[1:]):
        if (a[0].isalnum(), a) > (b[0].isalnum(), b):
            yield f"{page.relative_to(ROOT)}: {b} stands behind {a}"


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


def main():
    pages = sorted((ROOT / "docs").rglob("*.md"))
    failures = [why for page in pages for why in meanings(page)] + [
        *words(ROOT / "docs/reference/index.md"), *index(ROOT / "docs/words.md")]
    for f in failures:
        print("FAIL", f)
    print(f"{len(pages)} pages, {sum(len(LINK.findall(page.read_text())) for page in pages)} names in Lean, {len(failures)} failures")
    return bool(failures)


if __name__ == "__main__":
    sys.exit(main())

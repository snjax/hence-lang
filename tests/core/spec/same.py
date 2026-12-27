"""Do the sources still mean what they meant? This compares the specification that the reader makes of each source with the
one of the same source in an earlier commit. It covers all .hence files and the examples on the pages. Use it after a change
of many sources, such as another way to write a form, and after a change of the reader.

    same.py [--since COMMIT] [--reader TREE]

The working tree is compared with COMMIT, normally HEAD, and the reader of this tree reads both. If it cannot read a form
of the earlier sources any more, name another compiled worktree with --reader. That one then reads the earlier sources.

Lines and files do not count, and neither do the texts that repeat a part of the source. The names of `let` have no meaning
in a specification, so a source in which only they differ is counted apart. A source that both readers refuse has no
specification, so only the texts of the refusals are compared.

The exit code is 1 if a source means something else, can no longer be read or is gone."""
import argparse, difflib, io, json, re, shutil, subprocess, sys, tarfile, tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
sys.path[:0] = [str(ROOT), str(ROOT / "scripts"), str(ROOT / "untrusted")]
import test_core_docs as docs

# This runs in the tree of the reader. A file of properties is read as such.
ASK = """import json, sys
sys.path[:0] = [".", "scripts", "untrusted"]
import core_quick
paths = json.load(sys.stdin)
claims = [p for p in paths if core_quick.states(p)]
got = core_quick.read([p for p in paths if p not in claims]) | core_quick.read(claims, "--properties")
print(json.dumps({str(p): str(x) if isinstance(x, Exception) else x for p, x in got.items()}))"""
REPEATS = {"files", "readings", "source"}


def git(*args):
    return subprocess.run(["git", *args], cwd=ROOT, capture_output=True, check=True).stdout


def texts(commit=None):
    """All sources and pages of a commit, or of the working tree."""
    names = git("ls-tree", "-r", "-z", "--name-only", commit) if commit else git("ls-files", "-z", "--cached", "--others", "--exclude-standard")
    names = [n for n in names.decode().split("\0") if n.endswith((".hence", ".md"))]
    if commit:
        with tarfile.open(fileobj=io.BytesIO(git("archive", commit, "--", *names))) as tar:
            return {m.name: tar.extractfile(m).read().decode() for m in tar if m.isfile()}
    return {n: (ROOT / n).read_text() for n in names if (ROOT / n).is_file()}


def examples(page, text):
    """The examples of a page that are no excerpt of a file."""
    return [b for b in docs.blocks(page, text) if b.language == "hence" and "from" not in b.options] if page.endswith(".md") and Path(page).name not in docs.NOTES else []


def partners(then, now):
    """For each example of the earlier pages the number that it has now. Another example can stand before it, so equal texts
    belong together, and what changed between them in its order."""
    out = {}
    for page, text in then.items():
        old, new = ([b.source() for b in examples(page, x)] for x in (text, now.get(page, "")))
        for _, a, b, c, d in difflib.SequenceMatcher(None, old, new, autojunk=False).get_opcodes():
            out |= {(page, a + k + 1): c + k + 1 for k in range(min(b - a, d - c))}
    return out


def stored(found, folder, number=None):
    """Write the sources, and the examples of each page into a folder of its own. Returns the path of each by its name. `number`
    has the numbers of the examples today, for earlier pages."""
    out = {}

    def put(name, path, text):
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
        out[name] = str(path)
    for name, text in found.items():
        if name.endswith(".hence"):
            put(name, folder / name, text)
    for page, text in found.items():
        home = folder / "pages" / page
        if (blocks := examples(page, text)) and (folder / "examples").is_dir():
            shutil.copytree(folder / "examples", home / "examples")
        for k, b in enumerate(blocks, 1):
            today = k if number is None else number.get((page, k))
            put(f"{page}, example {today}" if today else f"{page}, example {k} of before", home / b.options.get("file", f"example-{k}.hence"), b.source() + "\n")
    return out


def read(tree, paths):
    """What the reader of a tree makes of each source, or its refusal as a text."""
    run = subprocess.run([sys.executable, "-B", "-c", ASK], cwd=tree, input=json.dumps(list(paths.values())), capture_output=True, text=True)
    if run.returncode:
        sys.exit(f"{tree} cannot read the sources:\n{run.stderr[-2000:]}")
    said = json.loads(run.stdout)
    return {name: meaning(said[str(Path(path).resolve())]) for name, path in paths.items()}


def meaning(x, inside=None):
    """A reading without lines, files and copies of the source."""
    if isinstance(x, dict):
        return {k: meaning(v, k) for k, v in x.items() if k != "line" and not (inside is None and k in REPEATS) and not (k == "text" and inside in ("owes", "fields"))}
    return [meaning(v, inside or "") for v in x] if isinstance(x, list) else x


def unnamed(x):
    if isinstance(x, dict):
        return {k: unnamed(v) for k, v in x.items() if k != "names"}
    return [unnamed(v) for v in x] if isinstance(x, list) else x


def unlined(refusal):
    return re.sub(r"\bline \d+", "line", refusal)


def differences(a, b, at=""):
    """The places where two readings differ, with both values."""
    if isinstance(a, dict) and isinstance(b, dict):
        for k in dict.fromkeys([*a, *b]):
            yield from differences(a.get(k), b.get(k), f"{at}.{k}" if at else k)
    elif isinstance(a, list) and isinstance(b, list) and len(a) == len(b) and any(isinstance(x, (dict, list)) for x in a):
        for k, (x, y) in enumerate(zip(a, b)):
            name = x.get("name") if isinstance(x, dict) else None
            yield from differences(x, y, f"{at}[{name or k}]")
    elif a != b:
        yield f"{at}: {short(a)} before, {short(b)} now"


def short(x):
    text = "nothing" if x is None else json.dumps(x, ensure_ascii=False)
    return text if len(text) < 160 else text[:157] + "..."


def compare(then, now):
    """The names of the sources by what became of them."""
    out = {k: [] for k in ("same", "names", "other", "refused", "gone", "readable", "neither", "words", "new")}
    for name in dict.fromkeys([*then, *now]):
        a, b = then.get(name), now.get(name)
        out["new" if a is None else "gone" if b is None
            else ("readable" if not isinstance(b, str) else "neither" if unlined(a) == unlined(b) else "words") if isinstance(a, str)
            else "refused" if isinstance(b, str)
            else "same" if a == b
            else "names" if unnamed(a) == unnamed(b) else "other"].append(name)
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--since", default="HEAD", metavar="COMMIT")
    ap.add_argument("--reader", type=Path, default=ROOT, metavar="TREE")
    args = ap.parse_args()
    with tempfile.TemporaryDirectory(prefix="hence-same-") as tmp, ThreadPoolExecutor(2) as pool:
        old, new = texts(args.since), texts()
        changed = sum(old.get(n) != new.get(n) for n in {**old, **new})
        paths = stored(old, Path(tmp).resolve() / "then", partners(old, new)), stored(new, Path(tmp).resolve() / "now")
        then, now = pool.map(read, (args.reader.resolve(), ROOT), paths)
    found = compare(then, now)
    for name in found["other"]:
        rows = list(differences(then[name], now[name]))
        print(f"{name} means something else", *(f"    {x}" for x in rows[:3]), *([f"    and {len(rows) - 3} more"] if len(rows) > 3 else []), sep="\n")
    for name in found["refused"]:
        print(f"{name} can no longer be read\n    {now[name]}")
    for name in found["gone"]:
        print(f"{name} is gone")
    for name in found["words"]:
        print(f"{name} was refused before and is refused now, with another text\n    before: {then[name]}\n    now:    {now[name]}")
    if found["neither"]:
        print("Refused as before, so there is nothing to compare:", *(f"    {x}" for x in found["neither"]), sep="\n")
    print(f"{changed} files differ from {args.since}. {len(now)} sources: {len(found['same'])} mean the same, {len(found['names'])} the same with other names of let, "
          f"{len(found['other'])} something else, {len(found['refused'])} can no longer be read, {len(found['readable'])} can be read now, {len(found['neither'])} are refused as before, {len(found['words'])} with another text, "
          f"{len(found['new'])} new, {len(found['gone'])} gone")
    return bool(found["other"] or found["refused"] or found["gone"])


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""Whether the tracked files, or the messages of the commits, hold something that is meant for the authors only.

    scripts/test_public.py [--words FILE] [--since COMMIT]

Everything tracked is public with the next push: pages, comments in sources and tests, scripts, stored results. This finds folders of a home
directory or of our own work, e-mail addresses, and commits that are named although they are not in the history. Names that nobody outside
should read cannot stand here either. Give them in a file outside of the repository, with one regular expression in each line. With --since, the
messages of the commits after that one are checked too, and lines that its files have already do not count, since they are public. A file can be
repaired, a message only by a new history, so they are listed apart.

The exit code is 0 only if everything was checked and nothing was found. It is 1 for a finding, and 2 if there is none but the names were not
checked. Before that, the check has to find what it plants in a small repository of its own.
"""
import argparse
import os
import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
FOLDER = re.compile(r"(?<![\w.])/(?:home|Users|mnt|root)/\w+|\.work/bet[a]/|(?<!\w)~/\.(?!foundry|elan|svm|cache|local|config|npm)\w+")
MAIL = re.compile(r"[\w.%+-]+@(?:[A-Za-z0-9-]+\.)+[A-Za-z]{2,}\b")
COMMIT = re.compile(r"(?<![\w.#-])[0-9a-f]{7,40}(?![\w-])")
OPEN = re.compile(r"@(?:[\w-]+\.)*example\.(?:org|com|net)$|^noreply@anthropic\.com$|^git@github\.com$")
DAY = 1767225635    # of the commits in the control. The name of the lost one begins with nine digits, like a plain number
LICENCE = re.compile(r"(?:^|/)(?:LICEN[CS]E|COPYING|NOTICE|THIRD.PARTY)[^/]*$|(?:^|/)licen[cs]es/", re.I)


def git(*args, root=ROOT, **more):
    return subprocess.run(["git", "-C", root, *args], check=True, capture_output=True, text=True, errors="replace", **more).stdout


def astray(names, root):
    """Those of these words that name a commit which is not in the history of this state."""
    names = sorted(names)
    said = git("cat-file", "--batch-check=%(objecttype) %(objectname)", root=root, input="".join(f"{n}^{{commit}}\n" for n in names)).splitlines()
    here = set(git("rev-list", "HEAD", root=root).split())
    return {n for n, row in zip(names, said) if row.startswith("commit ") and row.split()[1] not in here}


def read(text, words, licence=False):
    """What stands in this text: line, kind and words. The names of commits are only candidates."""
    for number, line in enumerate(text.splitlines(), 1):
        found = [("folder", m[0]) for m in FOLDER.finditer(line)] + [("name", m[0]) for w in words for m in w.finditer(line)]
        if "@" in line and not licence:
            found += [("address", m) for word in line.split() if "@" in word for m in MAIL.findall(word) if not OPEN.search(m)]
        # Git says later which of them are commits. Among short plain numbers and words some are by accident.
        found += [("commit", m) for m in COMMIT.findall(line) if len(m) in (*range(9, 13), 40) or len(m) in (7, 8) and not m.isdigit() and not m.isalpha()]
        yield from ((number, kind, word, line.strip()) for kind, word in found)


def public(rows, since, root):
    """The findings whose line is in the same file of that commit already."""
    old = {}
    for name in {r[0] for r in rows}:
        run = subprocess.run(["git", "-C", root, "show", f"{since}:{name}"], capture_output=True)
        old[name] = {line.strip() for line in run.stdout.decode(errors="replace").splitlines()} | ({name} if run.returncode == 0 else set())
    return [r for r in rows if r[4] in old[r[0]]]


def real(rows, root):
    lost = astray({word for _, _, kind, word, _ in rows if kind == "commit"}, root)
    return [r for r in rows if r[2] != "commit" or r[3] in lost]


def files(words, root=ROOT):
    """The findings in the tracked files and their names, and how many files are binary."""
    rows, binary = [], 0
    for name in filter(None, git("ls-files", "-z", root=root).split("\0")):
        rows += [(name, 0, kind, word, name) for _, kind, word, _ in read(name, words) if kind != "commit"]
        data = (root / name).read_bytes() if (root / name).is_file() else b""
        if b"\0" in data[:8000]:
            binary += 1
        else:
            rows += [(name, *r) for r in read(data.decode(errors="replace"), words, LICENCE.search(name))]
    return real(rows, root), binary


def messages(words, since, root=ROOT):
    rows = []
    for commit in filter(None, git("log", "-z", "--format=%h%n%B", f"{since}..HEAD", root=root).split("\0")):
        head, _, message = commit.partition("\n")
        rows += [(head, *r) for r in read(message, words)]
    return real(rows, root)


def show(title, rows, more=""):
    print(f"{title}: {len(rows)} findings{more}")
    for where, number, kind, word, line in rows:
        at = max(0, line.find(word) - 60)
        print(f"  {where}:{number}: {kind} {word}\n      {line[at:at + 160]}")


def control():
    """Plant one of each kind, next to words that are fine, and find exactly the planted ones."""
    with TemporaryDirectory(prefix="hence-public-") as tmp:
        root = Path(tmp)
        me = {f"GIT_{who}_{what}": x for who in ("AUTHOR", "COMMITTER") for what, x in (("NAME", "Test"), ("EMAIL", "test@example.org"), ("DATE", f"{DAY} +0000"))}

        def commit(name, text, message):
            (root / name).write_text(text)
            git("add", "-A", root=root)
            git("-c", "commit.gpgsign=false", "commit", "-qm", message, root=root, env=os.environ | me)
            return git("rev-parse", "HEAD", root=root).strip()
        git("init", "-q", "--object-format=sha1", root=root)
        first = commit("old.md", "Written by brass-kettle.\n", "The first one, by brass-kettle")
        lost = commit("gone.md", "x\n", "Not in the history later")
        git("reset", "-q", "--hard", first, root=root)
        house, mail = "/".join(("", "home", "somebody")), "somebody" + "@" + "mail.net"
        commit("new.md", f"{house}/notes, {mail}, {lost}, brass-kettle\n{first}, a@example.org, brass-kettles, https://example.org/home/page\n", f"Found by brass-kettle on {lost[:9]}, not on {first[:9]}")
        words = [re.compile(r"\bbrass-kettle\b")]
        rows, _ = files(words, root)
        old = public(rows, first, root)
        found = [(r[0], r[2], r[3]) for r in rows if r not in old]
        said = [(r[2], r[3]) for r in messages(words, first, root)]
    if (sorted(found) != [("new.md", "address", mail), ("new.md", "commit", lost), ("new.md", "folder", house), ("new.md", "name", "brass-kettle")]
            or [r[0] for r in old] != ["old.md"] or sorted(said) != [("commit", lost[:9]), ("name", "brass-kettle")]):
        raise SystemExit(f"test_public: the check does not find what it plants: {found}, {old}, {said}")


def main():
    p = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    p.add_argument("--words", type=Path, help="a file outside of the repository with names that nobody outside should read")
    p.add_argument("--since", help="the last public commit: also check the messages after it, and leave out the lines that it has")
    args = p.parse_args()
    words = []
    if args.words:
        if ROOT in args.words.resolve().parents:
            p.error("the file with the names must be outside of the repository")
        if not args.words.is_file():
            p.error(f"no such file: {args.words}")
        words = [re.compile(line) for line in args.words.read_text().splitlines() if line.strip() and not line.startswith("#")]
    control()
    rows, binary = files(words)
    known = public(rows, args.since, ROOT) if args.since else []
    rows = [r for r in rows if r not in known]
    show("Files", rows, f", and {len(known)} in lines that {args.since} has already" if args.since else "")
    print(f"  {binary} binary files are not read")
    if args.since:
        said = messages(words, args.since)
        show("Messages", said)
        rows += said
    if not words:
        print("NOT CHECKED: the names that nobody outside should read. This needs --words with a file that is not in the repository")
    raise SystemExit(1 if rows else 0 if words else 2)


if __name__ == "__main__":
    main()

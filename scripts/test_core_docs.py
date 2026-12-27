#!/usr/bin/env python3
"""Check every example in the documentation.

    python3 -B scripts/test_core_docs.py [--jobs N] [PAGE ...]            read and compile them, in seconds
    python3 -B scripts/test_core_docs.py --prove [--part K/N] [PAGE ...]  also prove what the pages call verified, and run their commands

A code block says behind its language what the test demands of it. GitHub and the website show nothing of that.

    ```hence                     a complete file. It is read and compiled to bytecode, or read if it holds properties
    ```hence verified            also proved
    ```hence refused             refused without a proof. The next block of text has to stand in what the command says
    ```hence unproved            refused by the proof, with the next block of text
    ```hence from=PATH           an excerpt of this file of the repository, which other tests prove. A line with … leaves some out,
                                 and comments of the file may be missing
    ```lean from=PATH            the same for sentences in Lean
    ```hence part                lines that need a contract around them, also with refused or verified
    ```hence file=Copy.hence     stored under this name, so that later blocks of the page can import it

The contract around a part is in a comment above it, where HERE stands for the lines:

    <!-- around: contract A { state x: UInt
      external f() { HERE } } -->

It holds for all parts below it, until the next such comment. Lines in a message count from the first line of the part.
All examples of a page are in one folder, beside a copy of examples/.

    ```text                      behind a refused example its message, and otherwise not tested
    ```text explain              stands in what `hence explain` says about the last example
    ```text build                the same for `hence build`, for a verified example
    ```text output               stands in what the last commands printed
    ```sh                        commands, run in order in one folder for each page. They have to succeed
    ```sh exit=3                 the last one ends with this code
    ```sh unrun                  not run, such as an installation

The commands begin in a folder that has only the examples with a name of their own outside of examples/. What a reader does not need can stand in a
comment: commands such as <!-- sh: hence examples -->, and an example that others import or that only shows that the text is right. Behind
"says:" is the message of a refused one:

    <!-- hence file=Copy.hence
    contract Copy { ... }
    -->
    <!-- hence refused part
    state x: uint
    says: unknown type uint
    -->

A page that tells its readers to build each example has this line, with the command in the words of the page:

    <!-- in one folder: hence build Name.hence out -->

Then the examples are proved as a reader does it: one after another in the same folder, each under the name of its contract, always with this
command. If it is refused because the package exists, the message has to name another folder that works.

In a text, … stands for anything within a line, and for any lines if it is alone in a line. Spaces at the ends of a line do not
count. Below "For example with" a number stands for any number: which call the search finds first may change with every version.
What the call breaks, in which method and line, and what it passes and changes still has to agree.
A block in another language is not tested, but a block without a language is an error.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor, as_completed
from dataclasses import dataclass, field
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from textwrap import dedent, indent
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "scripts"), str(ROOT / "untrusted")]
import core
import core_explain
import core_quick
import core_theorem

MARKS = {
    "hence": {"verified", "refused", "unproved", "part"},
    "lean": set(),
    "text": {"explain", "build", "output"},
    "sh": {"unrun"},
}
OPTIONS = {"hence": {"file", "from"}, "lean": {"from"}, "text": set(), "sh": {"exit"}}

# Rules for the development, and pages of older versions.
NOTES = {"AGENTS.md", "TASK.md", "ARCHITECTURE.md", "ARCHITECTURE.v0.md", "ALPHA.3.md"}


class Fault(Exception):
    """What is wrong with a page or an example, for its author."""


@dataclass
class Block:
    page: str
    line: int
    language: str
    marks: set
    options: dict
    text: str
    around: str = None
    # of an example
    path: Path = None
    first: int = 1      # the line of the file in which the lines of the block begin
    message: str = None
    explain: list = field(default_factory=list)
    build: list = field(default_factory=list)
    output: list = field(default_factory=list)

    @property
    def name(self):
        return f"{self.page}:{self.line}"

    def source(self):
        """The complete file."""
        if "part" not in self.marks:
            return self.text
        if self.around is None:
            raise Fault("a part needs a comment <!-- around: ... HERE ... --> above it")
        before, here, after = self.around.partition("HERE")
        if not here or "HERE" in after:
            raise Fault("the comment around a part has to contain HERE once")
        self.first = before.count("\n") + 2
        return f"{before}\n{self.text}\n{after}\n"

    def shift(self, said):
        """Lines are counted as in the block, as far as they are in it."""
        def moved(m):
            n = int(m[1]) - self.first + 1
            return f"line {n}" if 0 < n <= self.text.count("\n") + 1 else m[0]
        return re.sub(r"\bline (\d+)", moved, said)


def made(page, line, info, around):
    """A block with nothing in it yet. `info` is what stands behind the marks that begin it."""
    language, *words = info.split() or [""]
    return Block(page, line, language, {w for w in words if "=" not in w}, dict(w.split("=", 1) for w in words if "=" in w), "", around)


def blocks(page, text):
    """The code blocks of a page in Markdown."""
    out, fence, around, lines = [], None, None, text.split("\n")
    comment = None
    for n, line in enumerate(lines, 1):
        if fence:
            pad, mark, block, rows = fence
            if line.strip() == mark if mark == "-->" else re.fullmatch(rf"\s*{re.escape(mark[0])}{{{len(mark)},}}\s*", line):
                if mark == "-->" and rows and rows[-1].strip().startswith("says:"):
                    block.message = rows.pop().split("says:", 1)[1].strip()
                block.text = dedent("\n".join(rows)).strip("\n")
                fence = None
            else:
                rows.append(line)
            continue
        if comment is not None or line.strip().startswith("<!-- around:"):
            comment = [*(comment or []), line]
            if "-->" in line:
                around = "\n".join(comment).split("<!-- around:", 1)[1].rsplit("-->", 1)[0].strip()
                comment = None
            continue
        if m := re.fullmatch(r"(\s*)(`{3,}|~{3,})\s*([^`]*)", line):
            out.append(block := made(page, n, m[3], around))
            fence = m[1], m[2], block, []
        elif m := re.fullmatch(r"\s*<!-- (hence\b.*)", line):
            out.append(block := made(page, n, m[1], around))
            fence = "", "-->", block, []
        elif m := re.fullmatch(r"\s*<!-- sh: (.*) -->\s*", line):
            out.append(Block(page, n, "sh", set(), {}, m[1]))
    if fence:
        raise Fault(f"{page}:{fence[2].line}: this code block does not end")
    return out


def prepared(page, text):
    """The blocks of a page, with each text at the block that it is about."""
    faults, found, last, commands = [], blocks(page, text), None, None
    for b in found:
        if not b.language:
            faults.append(f"{b.name}: a code block names its language, or text")
        for word in sorted(b.marks - MARKS.get(b.language, b.marks)) + sorted(set(b.options) - OPTIONS.get(b.language, set(b.options))):
            faults.append(f"{b.name}: unknown mark {word}")
        if len(b.marks & {"verified", "refused", "unproved"}) > 1:
            faults.append(f"{b.name}: an example is either verified, refused or unproved")
        if b.language == "hence":
            last = b
        elif b.language == "sh":
            commands = b
        elif b.language == "text":
            if "output" in b.marks:
                if commands is None or "unrun" in commands.marks:
                    faults.append(f"{b.name}: there are no commands above this output")
                else:
                    commands.output.append(b)
            elif b.marks:
                if last is None or "from" in last.options:
                    faults.append(f"{b.name}: there is no example above that could give this text")
                elif "build" in b.marks and "verified" not in last.marks:
                    faults.append(f"{b.name}: only a verified example has a report")
                else:
                    (last.explain if "explain" in b.marks else last.build).append(b)
            elif last and last.message is None and last.marks & {"refused", "unproved"}:
                last.message = b.text
    for b in found:
        if b.marks & {"refused", "unproved"} and not b.message:
            faults.append(f"{b.name}: a refused example needs its message, in a block of text below it")
    return found, faults


def stands(text, said):
    """Whether these lines stand in what a command said."""
    rows, example = [], False
    for line in text.strip("\n").split("\n"):
        line = line.strip()
        row = ".*?".join(map(re.escape, line.split("…")))
        if example:
            row = re.sub(r"\b\d+\b", r"\\d+", row)
        rows.append(r"(?:.*\n)*?" if line == "…" else r"[ \t]*" + row + r"[ \t]*\n")
        example = example or line == "For example with"
    return re.search("^" + "".join(rows), said.rstrip("\n") + "\n", re.M) is not None


def excerpt(b):
    """Whether the block is a part of the file that it names, wherever that part is indented."""
    path = ROOT / b.options["from"]
    if not path.is_file():
        return f"there is no file {b.options['from']}"
    def bare(text):
        """Without empty lines and lines that hold only a comment."""
        return "".join(line + "\n" for line in text.split("\n") if line.strip() and not line.strip().startswith("//"))
    code = bare(path.read_text())
    parts = [bare(x) for x in re.split(r"^\s*…\s*$", b.text, flags=re.M)]
    for n in (0, 2, 4, 6):
        at = 0
        for part in parts:
            if (at := code.find(indent(part, " " * n), at)) < 0:
                break
            at += len(part)
        else:
            return None
    return f"this is no longer a part of {b.options['from']}"


def written(found, folder):
    """Store the examples of one page."""
    shutil.copytree(ROOT / "examples", folder / "examples", ignore=shutil.ignore_patterns("__pycache__"))
    faults = []
    for b in found:
        if b.language != "hence" or "from" in b.options:
            continue
        try:
            path = folder / b.options.get("file", f"example-{b.line}.hence")
            if path.resolve() != path or folder not in path.parents:
                raise Fault("the file has to be in the folder of the page")
            if path.exists():
                raise Fault(f"there is a file {b.options['file']} already")
            text = b.source()
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text + "\n")
            b.path = path
        except Fault as exc:
            faults.append(f"{b.name}: {exc}")
    return faults


def compared(b, refusal, final=True):
    """What is wrong if the example was refused with these lines, or accepted if there are none."""
    if refusal is None:
        return "this example is accepted, but the page says that it is refused" if final and "refused" in b.marks else None
    if not b.marks & {"refused", "unproved"}:
        return f"this example is refused:\n{refusal}"
    if not (stands(b.message, b.shift(refusal)) or stands("line …: " + b.message, b.shift(refusal))):
        return f"the message is another one than the page shows:\n{b.shift(refusal)}"
    return None


def unlisted(page, text):
    """The page about theorems has the checks behind "proved" in its tables, in the words and the order of the report."""
    if Path(page).name != "theorems.md":
        return []
    said = [row.split("|")[1].strip() for table in text.split("\n| The check |")[1:] for row in table.split("\n\n")[0].splitlines()[2:]]
    real = [name.format("Vault") for name, *_ in [*core_theorem.CHECKS, *core_theorem.EACH]]
    return [] if said == real else [f"{page}: the checks are {sorted({*said} - {*real})} here and {sorted({*real} - {*said})} in core_theorem.py, or their order differs"]


def quick(pages, jobs):
    """Read and compile all examples. What is wrong, and how many there are."""
    faults, examples = [], [b for found in pages.values() for b in found if b.path]
    said = core_quick.outcomes([b.path for b in examples], jobs)
    for b in examples:
        if fault := compared(b, said[b.path.resolve()]):
            faults.append(f"{b.name}: {fault}")
    asked = [b for b in examples if b.explain and said[b.path.resolve()] is None]
    with ThreadPoolExecutor(jobs) as pool:
        for b, text in zip(asked, pool.map(lambda b: "\n".join(core_explain.show(core_explain.explained(b.path))), asked)):
            faults += [f"{t.name}: hence explain says something else:\n{b.shift(text)}" for t in b.explain if not stands(t.text, b.shift(text))]
    return faults, len(examples)


def command(*args, folder, seconds):
    run = subprocess.run([*core.BOUND, sys.executable, "-B", ROOT / "scripts/hence.py", *args], cwd=folder, text=True, timeout=seconds,
                         stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    return run.returncode, run.stdout, run.stderr


ONE_FOLDER = re.compile(r"^<!-- in one folder: (hence build Name\.hence (\S+)) -->$", re.M)


def typed(found, seconds):
    """Build the examples of a page as a reader does, with the one command that the page gives."""
    faults, (package, *blocks) = [], found
    with TemporaryDirectory(prefix="hence-docs-") as tmp:
        for b in blocks:
            name = re.findall(r"^contract (\w+)", b.source(), re.M)[-1]
            (Path(tmp) / f"{name}.hence").write_text(b.path.read_text())
            code, out, err = command("build", f"{name}.hence", package, folder=tmp, seconds=seconds)
            if code == 1 and " exists" in err:
                other = re.search(r"for example (\S+)$", err.strip())
                if not other:
                    faults.append(f"{b.name}: whoever types the command of the page again gets no way to go on:\n{err}")
                    continue
                code, out, err = command("build", f"{name}.hence", other[1], folder=tmp, seconds=seconds)
            faults += judged(b, code, out, err)
    return faults


def proved(b, seconds):
    """Build or prove one example, and compare what the command says."""
    folder, name = b.path.parent, b.path.name
    prove = core_quick.states(b.path)
    with TemporaryDirectory(prefix="hence-docs-") as tmp:
        code, out, err = command(*(("prove", name) if prove else ("build", name, Path(tmp) / "package")), folder=folder, seconds=seconds)
    return judged(b, code, out, err)


def judged(b, code, out, err):
    """What is wrong with the answer to one example."""
    if code not in (0, 3):
        return [f"{b.name}: exit code {code}\n{err}"]
    if code == 0 and "unproved" in b.marks:
        return [f"{b.name}: this example verifies, but the page says that the proof fails"]
    if fault := compared(b, out if code else None):
        return [f"{b.name}: {fault}"]
    return [f"{t.name}: hence build says something else:\n{b.shift(out)}" for t in b.build if not stands(t.text, b.shift(out))]


def played(found, seconds):
    """Run the commands of one page, all in one shell, so that a variable lasts to the next block."""
    commands = [b for b in found if b.language == "sh" and "unrun" not in b.marks]
    with TemporaryDirectory(prefix="hence-docs-") as tmp:
        tools, home = Path(tmp) / "tools", Path(tmp) / "home"
        tools.mkdir(), home.mkdir()
        for b in found:
            if b.path and not b.options.get("file", "examples/").startswith("examples/"):
                path = home / b.options["file"]
                path.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy(b.path, path)
        shim = tools / "hence"
        shim.write_text(f'#!/bin/sh\n[ "$1" = --version ] && exec echo hence\nexec {sys.executable} -B {ROOT}/scripts/hence.py "$@"\n')
        shim.chmod(0o755)
        script = "".join(f"trap 'printf \"\\n@@stopped %s at: %s\\n\" $? \"$BASH_COMMAND\"' ERR\n{b.text}\nprintf '\\n@@end {i} %s\\n' $?\n"
                         for i, b in enumerate(commands))
        env = os.environ | {"PATH": f"{tools}:{os.environ['PATH']}"}
        run = subprocess.run([*core.BOUND, "bash"], input=script, cwd=home, env=env, text=True, timeout=seconds, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT)
    faults, rest = [], run.stdout
    for i, b in enumerate(commands):
        said, mark, rest = rest.partition(f"\n@@end {i} ")
        if not mark:
            return [*faults, f"{b.name}: the commands did not end:\n{said}"]
        code, _, rest = rest.partition("\n")
        want = b.options.get("exit", "0")
        stops = re.findall(r"^@@stopped (\d+) at: (.*)", said, re.M)
        if code != want or stops[:-1] or want == "0" and stops:
            faults.append(f"{b.name}: exit code {code} instead of {want}:\n{said.strip()}")
        faults += [f"{t.name}: the commands print something else:\n{said.strip()}" for t in b.output if not stands(t.text, said)]
    return faults


def documentation():
    """The pages of the documentation."""
    found = [*ROOT.glob("*.md"), *(p for folder in ("docs", "examples") for p in ROOT.glob(f"{folder}/**/*.md"))]
    return sorted(str(p.relative_to(ROOT)) for p in found if p.name not in NOTES)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("pages", nargs="*", metavar="PAGE", help="default: README.md and all pages in docs/ and examples/")
    parser.add_argument("--prove", action="store_true", help="also prove and run the commands")
    parser.add_argument("--part", default="1/1", metavar="K/N", help="with --prove only every N-th proof, from the K-th on")
    parser.add_argument("--jobs", type=int, default=min(8, os.cpu_count() or 1), help="default: %(default)s")
    parser.add_argument("--proofs", type=int, default=1, help="proofs at the same time, which share the threads of Lean. Default: %(default)s")
    parser.add_argument("--seconds", type=int, default=600, help="limit for a proof, default: %(default)s")
    args = parser.parse_args()
    k, n = map(int, args.part.split("/"))
    if not 1 <= k <= n:
        parser.error("--part needs K/N with K from 1 to N")
    start, faults, pages, together = time.monotonic(), [], {}, {}
    core.core_solvers.find()
    with TemporaryDirectory(prefix="hence-docs-") as tmp:
        for i, page in enumerate(args.pages or documentation()):
            path = Path(page) if args.pages else ROOT / page
            try:
                pages[page], more = prepared(page, text := path.read_text())
            except Fault as exc:
                faults.append(str(exc))
                continue
            faults += more + unlisted(page, text) + written(pages[page], Path(tmp).resolve() / f"{i}")
            if m := ONE_FOLDER.search(text):
                together[page] = m[2]
                if f"`{m[1]}`" not in text:
                    faults.append(f"{page}: its text does not give the command {m[1]}")
        found = [b for bs in pages.values() for b in bs]
        for b in found:
            if "from" in b.options and (fault := excerpt(b)):
                faults.append(f"{b.name}: {fault}")
        more, compiled = quick(pages, args.jobs)
        faults += more
        examples = [b for b in found if b.language == "hence"]
        proofs = [b for b in examples if b.marks & {"verified", "unproved"} and b.path]
        shells = [bs for bs in pages.values() if any(b.language == "sh" and "unrun" not in b.marks for b in bs)]
        untested = [b.name for b in found if b.language == "text" and not b.marks and not any(b.text is e.message for e in examples)]
        print(f"{len(pages)} pages, {len(examples)} examples: {compiled} compiled, {sum('refused' in b.marks for b in examples)} refused, "
              f"{sum('from' in b.options for b in examples)} from tested files, {len(proofs)} to prove. {len(untested)} texts are not tested. "
              f"{time.monotonic() - start:.0f} s", flush=True)
        if args.prove and not faults:
            rows = [(typed, [package, *(b for b in proofs if b.page == page)], f"{page}, in one folder") for page, package in together.items()]
            todo = [*rows, *((proved, b, b.name) for b in proofs if b.page not in together), *((played, bs, f"{bs[0].page}, commands") for bs in shells)][k - 1::n]
            if args.proofs > 1:
                threads = int(os.environ.get("LEAN_NUM_THREADS") or os.cpu_count())
                os.environ["LEAN_NUM_THREADS"] = str(max(2, threads // args.proofs))
            with ThreadPoolExecutor(args.proofs) as pool:
                def timed(run, what):
                    begin = time.monotonic()
                    try:
                        return run(what, args.seconds), time.monotonic() - begin
                    except subprocess.TimeoutExpired:
                        return [f"no answer in {args.seconds} seconds"], time.monotonic() - begin
                runs = {pool.submit(timed, run, what): name for run, what, name in todo}
                for run in as_completed(runs):
                    more, took = run.result()
                    print(f"{runs[run]}  {took:.0f} s  {'FAILED' if more else 'as the page says'}", flush=True)
                    faults += more
    raise SystemExit("\n\n".join(faults) or 0)


if __name__ == "__main__":
    main()

"""Compile contracts from a mathematical specification, and prove what their bytecode does.

  hence examples                    copy the example contracts into ./examples
  hence explain SOURCE              list every method and what can make it revert
  hence build SOURCE PACKAGE        compile the contract and prove the theorem about its bytecode
  hence verify SOURCE PACKAGE       check a package that you received against your own source
  hence prove PROPERTIES            prove the properties in a file, with --package DIR for the bytecode
  hence theorem [PROJECT]           check the theorems in Lean in PROJECT/theorems, with --package DIR for the bytecode
  hence import INPUT WORK           draft a specification for a contract of solc or Vyper, and compare both

hence COMMAND --help lists the options of a command.
The guide is at https://hence-lang.org/docs/."""
import signal
if __name__ == "__main__" and signal.getsignal(signal.SIGINT) != signal.SIG_IGN:
    signal.signal(signal.SIGINT, signal.SIG_DFL)    # until core_stop.ready there is nothing to tidy up
import os
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

import core_stop

ROOT = Path(__file__).resolve().parents[1]


def examples(rest):
    """The archive has no other way to show them. An existing folder stays as it is."""
    if rest:
        print("usage: hence examples", file=sys.stderr)
        return 2
    try:
        if os.path.lexists("examples"):
            raise FileExistsError("examples exists here, and it stays as it is. Run the command in another folder for fresh ones")
        # Beside it first, so that a full disk or a stop leaves no part of it.
        with TemporaryDirectory(dir=".", prefix=".examples-") as tmp:
            shutil.copytree(ROOT / "examples", Path(tmp) / "examples", ignore=shutil.ignore_patterns("__pycache__"))
            os.rename(Path(tmp) / "examples", "examples")
    except shutil.Error as exc:     # one row for each file: from, to and why
        print(f"hence: {exc.args[0][0][2]}", file=sys.stderr)
        return 1
    except OSError as exc:
        print(f"hence: {exc}", file=sys.stderr)
        return 1
    print("Created examples/")
    return 0


def main(argv):
    """The programs of the engine define their options, messages and exit codes."""
    command, rest = (argv[0], argv[1:]) if argv else (None, [])
    if command in ("build", "verify"):
        import core
        return core.main(argv, "hence")
    if command == "explain":
        import core_explain
        return core_explain.main(rest, "hence")
    if command == "prove":
        import core_property
        return core_property.main(rest, "hence")
    if command == "theorem":
        import core_theorem
        return core_theorem.main(rest, "hence")
    if command == "import":
        import core_import
        return core_import.main(rest, "hence")
    if command == "examples":
        return examples(rest)
    if command in (None, "help", "-h", "--help"):
        print(__doc__)
        return 0 if command else 2
    print(f"hence: there is no command {command}. hence --help lists them.", file=sys.stderr)
    return 2


def answered(code):
    """npm/hence.cjs believes an exit code only after this line. A damaged engine can end with 0 and without a result."""
    if channel:
        os.write(int(channel), f"answered {code}".encode())
    return code


if __name__ == "__main__":
    channel = os.environ.pop("HENCE_ANSWER", None)  # not for the programs that this one starts
    core_stop.ready()
    try:
        code = main(sys.argv[1:])
        sys.stdout.flush()
    except OSError as exc:
        # Mostly the output: the disk is full, or the reader has gone, as after `| head`.
        print(f"hence: {exc}", file=sys.stderr)
        os.dup2(os.open(os.devnull, os.O_WRONLY), 1)    # Python would try the rest once more and report it again
        code = 1
    except KeyboardInterrupt:
        print("hence: stopped", file=sys.stderr)
        code = 130
    except SystemExit as exc:
        code = exc.code or 0
        if isinstance(code, str):
            print(code, file=sys.stderr)
            code = 1
    raise SystemExit(answered(code))

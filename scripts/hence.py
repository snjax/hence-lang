"""Compile contracts from a mathematical specification, and prove what their bytecode does.

  hence examples                    copy the example contracts into ./examples
  hence explain SOURCE              list every method and what can make it revert
  hence build SOURCE PACKAGE        compile the contract and prove the theorem about its bytecode
  hence verify SOURCE PACKAGE       check a package that you received against your own source
  hence prove PROPERTIES            prove the properties in a file, with --package DIR for the bytecode

hence COMMAND --help lists the options of a command.
The guide is at https://hence-lang.org/docs/."""
from pathlib import Path
import shutil
import sys

ROOT = Path(__file__).resolve().parents[1]


def examples(rest):
    """The archive has no other way to show them. An existing folder stays as it is."""
    if rest:
        print("usage: hence examples", file=sys.stderr)
        return 2
    try:
        shutil.copytree(ROOT / "examples", "examples", ignore=shutil.ignore_patterns("__pycache__"))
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
    if command == "examples":
        return examples(rest)
    if command in (None, "help", "-h", "--help"):
        print(__doc__)
        return 0 if command else 2
    print(f"hence: there is no command {command}. hence --help lists them.", file=sys.stderr)
    return 2


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))

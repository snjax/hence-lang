"""Compile contracts from a mathematical specification, and prove what their bytecode does.

  hence examples                    copy the example contracts into ./examples
  hence explain SOURCE              list every method and what can make it revert
  hence build SOURCE PACKAGE        compile the contract and prove the theorem about its bytecode
  hence verify SOURCE PACKAGE       check a package that you received against your own source
  hence prove PROPERTIES            prove the properties in a file, with --package DIR for the bytecode

hence COMMAND --help lists the options of a command.

One engine, Core, does all of this. The profiles of alpha.3 are still there for sources and packages that were
made for them. With --engine alpha the source chooses its profile, and --engine NAME chooses one directly.
hence --engine alpha --help lists the profiles and the commands that only they have."""
import argparse
import sys

CORE = "explain", "build", "verify", "prove"
NOTE = "hence: this was done with Core, the default engine. What was made for alpha.3 needs --engine alpha."


def run_core(command, rest, note):
    """The programs of Core define their options, messages and exit codes."""
    if command in ("build", "verify"):
        import core
        return core.main([command, *rest], "hence", note)
    if command == "explain":
        import core_explain
        return core_explain.main(rest, "hence", note)
    import core_property
    return core_property.main(rest, "hence", note)


def main(argv):
    """Only the command line chooses the engine. No engine takes over what another one refused."""
    pick = argparse.ArgumentParser(prog="hence", usage="hence COMMAND [--engine NAME] ...", add_help=False)
    pick.add_argument("--engine")
    found, rest = pick.parse_known_args(argv)
    command = rest[0] if rest else None
    if found.engine is None and command in (None, "help", "-h", "--help"):
        print(__doc__)
        return 0 if command else 2
    if found.engine == "core" and command not in CORE:
        raise SystemExit(f"hence: --engine core belongs to {', '.join(CORE[:-1])} or {CORE[-1]}")
    if found.engine in (None, "core") and command in CORE:
        note = NOTE if found.engine is None else None
        try:
            return run_core(command, rest[1:], note)
        except SystemExit as stop:
            if stop.code == 2 and note:
                print(note, file=sys.stderr)
            raise
    import hence_alpha
    return hence_alpha.main(rest if found.engine == "alpha" else argv)


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))

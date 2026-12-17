"""Prove guard bounds both in the pure DSL and for installed Fixed code."""
from pathlib import Path
from tempfile import TemporaryDirectory
import re

import fixed_rules
import fixed_views as compiler


def reject_invalid_declarations(src):
    # One Lean session, one independent contract per malformed declaration.
    header, body = src.partition("contract ")[::2]
    variants = [
        ("error Zero()", "error Zero()\n  error Zero()", "duplicate ABI error"),
        ("else Zero()", "else Zerp()", "unknown ABI error"),
        ("else AboveLimit(n)", "else AboveLimit()", "wrong argument count for ABI error"),
    ]
    program = header + "\n".join(
        "contract " + body.replace("SpendingLimit", f"Invalid{i}").replace(before, after)
        for i, (before, after, _) in enumerate(variants))
    try:
        compiler.fixed._lake("env", "lean", "--trust=0", "--stdin", source=program)
    except RuntimeError as exc:
        for _, _, diagnostic in variants:
            if diagnostic not in str(exc):
                raise
    else:
        raise AssertionError("invalid error declaration accepted")


def check(tmp):
    src = compiler.fixed.ROOT / "examples/fixed/SpendingLimit.lean"
    text = src.read_text()
    rule_file = src.with_suffix(".rules")
    rules = fixed_rules.read(rule_file)
    package = tmp / "package"
    compiler.run("build", src, package, "native")
    reject_invalid_declarations(text)
    fixed_rules.prove(src, rules, None, package, "native")
    plain = tmp / src.name
    plain.write_text(re.sub(r" else \w+\(.*\)|^  error .*\n", "", text, flags=re.M))
    fixed_rules.prove(plain, rules, None, None, None)

    # n = 10 succeeds for a sufficiently funded caller.
    stronger = tmp / rule_file.name
    stronger.write_text(rule_file.read_text().replace("<= 10", "<= 9"))
    try:
        fixed_rules.prove(src, fixed_rules.read(stronger), None, None, None)
    except SystemExit as exc:
        if "omega could not prove" not in str(exc):
            raise
    else:
        raise AssertionError("proved an invalid tighter bound")
    print("Verified typed and plain guard premises, rejected an invalid bound and three malformed contracts")


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        check(Path(folder))

"""Replay a guarded intermediate read and its wrong-slot compiler mutation."""
import json
import re
from unittest.mock import patch

from allowance_fixture import ROOT
import fixed_views as views


def main():
    source = ROOT / "tests" / "ReceiptGate.lean"
    program = source.read_text()
    views.build_modules(*views.MIXED, *views.address_modules(program))
    plan = views.propose(views.prelude(source), source.stem)
    sends = plan[-2]
    mint, claim = sends
    assert mint["senderBase"] == claim["senderBase"] == 2
    assert "effect" not in claim

    def package():
        with patch.object(views, "propose", return_value=plan):
            return views.generate_package("build", source, None, "native", program, mixed_built=True)

    valid = package()
    assert json.loads(valid["assumptions.json"])["calls"][1]["senderBase"] == 2
    views.replay(valid, "native")

    # Regenerate bytecode, dispatch, creation, traces and statement around
    # a wrong scalar SLOAD. The DSL and ABI stay exactly the same.
    del claim["senderBase"]
    wrong = package()
    assert wrong["runtime.hex"] != valid["runtime.hex"]
    assert wrong["abi.json"] == valid["abi.json"]
    try:
        views.replay(wrong, "native")
    except SystemExit as error:
        line = wrong["Certificate.lean"].split("theorem moveStep1 :")[0].count("\n") + 1
        lines = wrong["Certificate.lean"].splitlines()
        end = next(i for i, row in enumerate(lines) if row.startswith("theorem moveSemantics "))
        errors = re.findall(r"Certificate\.lean:(\d+):\d+: error:", str(error))
        if not errors or not all(line <= int(i) <= end for i in errors):
            raise
    else:
        raise AssertionError("accepted a scalar slot in place of the caller balance")
    print("Verified intermediate caller guard and rejected a regenerated wrong-slot image.")


if __name__ == "__main__":
    main()

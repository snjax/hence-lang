"""Check indexed transfers and replay compiler mistakes against the unchanged DSL."""
import re
from unittest.mock import patch

from allowance_fixture import ROOT
import fixed_views as views


def check(name, method, *, drop, ack=False):
    source = ROOT / "tests" / f"{name}.lean"
    program = source.read_text()
    if ack:
        head = f"external {method}(to : address, n : uint256)"
        assert program.count(head) == 1
        program = program.replace(head, head + " : bool")
    plan = views.propose(views._prelude(name, program), name)
    row = plan[2].rows[method]
    assert row["senderBase"] == (3 if drop else 4)

    def package():
        with patch.object(views, "propose", return_value=plan):
            return views.generate_package("build", source, None, "native", program, mixed_built=True)

    valid = package()
    views.replay(valid, "native")
    assert bool(row.get("ack")) == ack
    if ack:
        # Keep the declared bool result while replacing RETURN with STOP.
        del row["ack"]
    elif drop:
        # The ordinary action with empty writes should not prove a transfer.
        del row["senderBase"]
    else:
        # A shifted ledger still preserves the shape of the ABI and logs.
        row["senderBase"] += 1
    wrong = package()
    assert wrong["runtime.hex"] != valid["runtime.hex"]
    assert wrong["abi.json"] == valid["abi.json"]
    try:
        views.replay(wrong, "native")
    except SystemExit as error:
        cert = wrong["Certificate.lean"]
        start = cert.index("theorem localSemantics :")
        end = cert.index("theorem preserved :" if ack else "theorem updates :", start)
        lines = range(cert.count("\n", 0, start) + 1, cert.count("\n", 0, end) + 1)
        errors = re.findall(r"Certificate\.lean:(\d+):\d+: error:", str(error))
        if not errors or not all(int(i) in lines for i in errors):
            raise
    else:
        raise AssertionError(f"accepted incorrect indexed transfer in {name}")
    print(f"{name}.{method} verified and regenerated wrong transfer rejected.")


if __name__ == "__main__":
    views.build_modules(*views.MIXED, *views.address_modules((ROOT / "tests/LPTransfer.lean").read_text()))
    check("TransferVault", "give", drop=False)
    check("LPTransfer", "transfer", drop=True)
    check("TransferVault", "give", drop=False, ack=True)

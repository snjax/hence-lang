"""Replay sender-funded local balance transfers, with and without a bool reply."""
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory
from unittest.mock import patch

import fixed_views as views
from test_fixed_views import priced

SOURCE = views.fixed.ROOT / "examples/fixed/Points.lean"
METHODS = {"totalSupply()", "balanceOf(address)", "transfer(address,uint256)"}


def check(source, package, *, typed):
    gas = priced("build", source, package, METHODS, "native")
    assert not (package / "assumptions.json").exists()
    assert "Timed.Total " in (package / "Expected.lean").read_text()
    assert "Batch.Local.certify " in (package / "Certificate.lean").read_text()
    abi = json.loads((package / "abi.json").read_text())
    ctor, = (row for row in abi if row["type"] == "constructor")
    transfer, = (row for row in abi if row.get("name") == "transfer")
    assert [arg["type"] for arg in ctor["inputs"]] == (["uint256"] if typed else [])
    assert [arg["type"] for arg in transfer["outputs"]] == (["bool"] if typed else [])
    assert priced("verify", source, package, METHODS, "native") == gas
    print(f"{source.stem} local deployment, totality and gas verified", flush=True)


def conservation():
    # Compile all refusals in one process. A different parse failure does
    # not count as a rejection by the inference rule.
    cases = [
        ("", "credits[src] -= n, credits[dst] = ?", "expected one matching invariant"),
        ("invariant sumsTo a.deposits a.issued", "credits[src] -= n, credits[dst] = ?",
         "expected one matching invariant"),
        ("invariant sumsTo a.credits a.issued invariant sumsTo a.credits a.cap",
         "credits[src] -= n, credits[dst] = ?", "expected one matching invariant"),
        ("invariant sumsTo a.credits a.issued", "credits[src] = ?, credits[dst] = ?",
         "expected exactly one explicit delta"),
        ("invariant sumsTo a.credits a.issued", "credits[src] -= n, credits[dst] = ?, issued -= n",
         "ambiguous balance change"),
        ("invariant sumsTo a.credits a.issued", "credits[src] = n, issued = ?",
         "expected a balance change with += or -="),
    ]
    source = "import FormalEVM.DSL.Fixed.Balances\nopen FormalEVM DSL.Fixed DSL.Fixed.Concise\n"
    for i, (law, writes, _) in enumerate(cases):
        source += f"""
contract Negative{i} (a, ctx) {{
  state credits, deposits : Nat[address]
  state issued, cap : Nat
  {law}
  external move(src : address, dst : address, n : uint256) =>
    update a {{ {writes} }}
}}
"""
    try:
        views.fixed._lake("env", "lean", "--trust=0", "--stdin", source=source)
    except RuntimeError as exc:
        reasons = [reason for _, _, reason in cases]
        if str(exc).count("error: ") != len(cases) or any(
                str(exc).count("error: " + reason) != reasons.count(reason) for reason in reasons):
            raise
    else:
        raise AssertionError("accepted unconstrained or ambiguous balance changes")


def reject_shifted(package):
    # Regenerate the image and all witnesses with a consistent but misplaced
    # transfer. Only replay against the unchanged DSL should detect the shift.
    proposal = views.propose(views.prelude(SOURCE), SOURCE.stem)
    row = proposal[2].rows["transfer"]
    assert row["senderBase"] == 1
    row["senderBase"] += 1
    with patch.object(views, "propose", return_value=proposal):
        wrong = views.generate_package("build", SOURCE, None, "native", SOURCE.read_text())
    assert wrong["runtime.hex"] != (package / "runtime.hex").read_text()
    assert wrong["abi.json"] == (package / "abi.json").read_text()
    try:
        views.replay(wrong, "native")
    except SystemExit as exc:
        lines = wrong["Certificate.lean"].splitlines()
        errors = re.findall(r"(\w+\.lean):(\d+):\d+: error:", str(exc))
        if not errors or any(file != "Certificate.lean" or
                             "replay_address_updates" not in lines[int(n)-1] for file, n in errors):
            raise
    else:
        raise AssertionError("accepted a shifted transfer balance table")
    print("Shifted transfer rejected by Lean replay", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions must be enabled")
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        check(SOURCE, folder / "points", typed=True)
        conservation()
        other = folder / "Credits.lean"
        other.write_text(SOURCE.read_text().replace("contract Points", "contract Credits")
                         .replace("initial : uint256", "").replace("initial", "7")
                         .replace(" : bool =>", " =>"))
        check(other, folder / "credits", typed=False)
        reject_shifted(folder / "points")

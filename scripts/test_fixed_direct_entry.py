"""Replay local pair histories without TLOAD and check the external-call boundary."""
from pathlib import Path
from tempfile import TemporaryDirectory

import fixed_views as v
import fixed_pair_certificate as pairs
import lake_build
import verify
from test_fixed_pair_certificate import GRANTS, TICKETS


# The direct certificate cannot serve as an unrestricted gated one. Empty
# groups are legal, while even a single external read or write needs a gate.
POLICY = """import Certificate
import FormalEVM.IR.Auto.Batch.PairHistory
open FormalEVM IR.Auto FixedRequest
example : Batch.PairHistory.Total boot code creationPlan _root_.SUBJECT.init slots pairBase
    Safe router events _root_.SUBJECT.methods groups pairReadIds pairWriteIds false := by
  fail_if_success exact FixedRequest.certified.total
  exact FixedRequest.certified.localTotal (by rfl)
example : Coverage.localRows [⟨[], .sequence (fun (_ : Unit) => True)⟩] = true := by rfl
example : Coverage.localRows [⟨[0], .sequence (fun (_ : Unit) => True)⟩] = false := by rfl
example : Coverage.localRows [⟨[0], .remote (fun (_ : Unit) => True)⟩] = false := by rfl
"""


def check(path, directory, **options):
    program = path.read_text()
    files = v.generate_package("build", path, directory, "native", program,
                               mixed_built=True, guarded=False, **options)
    assert pairs.direct(bytes.fromhex(files["runtime.hex"]))
    with TemporaryDirectory() as tmp:
        report = v.replay(files, "native", Path(tmp))
        lake_build.read(["lean", "--trust=0", "--stdin"], env=verify.environment(Path(tmp)),
                        cwd=v.fixed.ROOT, text=True, input=POLICY.replace("SUBJECT", path.stem), check=True)
    v.finish("build", path, directory, "native", files, report)
    for action in ("verify", "renew"):
        regenerated = v.generate_package(action, path, directory, "native", program, mixed_built=True)
        assert files == regenerated, action


def regression(token):
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        tickets = root / "Tickets.lean"
        tickets.write_text(TICKETS)
        try:
            v.generate_package("build", tickets, root, "native", TICKETS,
                               mixed_built=True, guarded=False)
        except ValueError as exc:
            if "without external calls" not in str(exc):
                raise
        else:
            raise AssertionError("direct entry accepted for a contract with CALL")
        grants = root / "Grants.lean"
        grants.write_text(GRANTS.replace(" : bool =>", " =>"))
        check(grants, root / "grants")
        check(token, root / "token", expected_calls=100,
              zero_transfer_percent=20, allow_constructor_suffix=True)


if __name__ == "__main__":
    source = v.fixed.ROOT / "examples/fixed/Token.lean"
    v.build_modules(*v.MIXED, *v.address_modules(source.read_text()), "IR.Auto.Batch.PairHistory")
    regression(source)

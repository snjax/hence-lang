"""Check that a logged pre-state address has a proven ABI width."""
from pathlib import Path
from tempfile import TemporaryDirectory

import fixed_views


SOURCE = """import FormalEVM.DSL.Fixed.Syntax
namespace Logged
open FormalEVM DSL.Fixed
open scoped DSL.Fixed

structure State where
  recipient : Nat

invariant (_s) := True

def previous : Event := ⟨"Previous", [(.scalar .address, true)]⟩
def events := [previous]

def init : Constructor State :=
  creation (msg) () => return {recipient := msg.sender}

def methods : List (Endpoint State) := api (s, _msg) {
  view current() : address => pure s.recipient
  external change(next : address) =>
    update s { recipient = next } emit previous(s.recipient)
}
end Logged
"""


def main():
    with TemporaryDirectory() as directory:
        root = Path(directory)
        source = root / "Logged.lean"
        # The old address must fit because it is observable through current().
        source.write_text(SOURCE)
        fixed_views.run("build", source, root / "getter")

        # The public field is now full width. Only the declared invariant
        # justifies encoding the previous recipient in the event payload.
        wide = SOURCE.replace("current() : address", "current() : uint256").replace(
            "(.scalar .address, true)", "(.scalar .address, false)")
        source.write_text(wide.replace("(_s) := True", "(s) := s.recipient < 2^160"))
        fixed_views.run("build", source, root / "invariant")

        # A call with 2^160 followed by change(0) would publish an invalid
        # address. The second call's own argument is perfectly canonical.
        source.write_text(wide.replace("next : address", "next : uint256"))
        bad = root / "unbounded"
        try:
            fixed_views.run("build", source, bad)
        except SystemExit as exc:
            if "Certificate.lean" not in str(exc) or "WidthGuard.Implements" not in str(exc):
                raise
            assert not bad.exists()
            print("Rejected an unbounded uint256 used as the previous address")
        else:
            raise AssertionError("accepted an event without a proven address width")


if __name__ == "__main__":
    main()

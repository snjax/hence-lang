"""Check the exact ABI obligation emitted by Fixed upgrades and its optional binding."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

import fixed_upgrade as up


HEADERS = """import FormalEVM.IR.Auto.Batch.Extension
open FormalEVM DSL.Fixed IR.Auto.Batch

def readAt : Header := ⟨"readAt", [.scalar .address], [.scalar .uint], true⟩
def setPair : Header := ⟨"setPair", [.vector .uint 2], [], false⟩
def oldEvent : Event := ⟨"Set", [(.scalar .address, true), (.scalar .uint, false)]⟩
def Earlier.abi : Interface := ⟨[], [readAt, setPair], [oldEvent]⟩
"""


def check_headers():
    # Adding overloads and events, changing the constructor and reordering
    # declarations all preserve the previously published runtime interface.
    extra = """def Later.abi : Interface :=
  ⟨[.scalar .address], [setPair, { readAt with inputs := [] }, readAt],
    [{ oldEvent with name := "Another" }, oldEvent]⟩
"""

    def check(sources):
        # Run one elaboration per expected diagnostic. Each namespace emits
        # exactly one unchanged copy of the generated theorem.
        body = "".join(f"namespace Variant{k}\n{source}\n{up.ABI_PROOF}end Variant{k}\n"
                       for k, source in enumerate(sources))
        up.views.fixed._lake("env", "lean", "--trust=0", "--stdin", source=HEADERS + body)

    check(["def Later.abi := Earlier.abi", extra])
    cases = {
        "published method removed or changed": [
            "methods := [readAt]",
            'methods := [{ readAt with name := "renamed" }, setPair]',
            "methods := [{ readAt with inputs := [.scalar .uint] }, setPair]",
            "methods := [readAt, { setPair with inputs := [.scalar .uint, .scalar .uint] }]",
            "methods := [{ readAt with outputs := [.scalar .address] }, setPair]",
            "methods := [{ readAt with view := false }, setPair]",
        ],
        "published event removed or changed": [
            "events := []",
            'events := [{ oldEvent with name := "Reset" }]',
            'events := [⟨"Set", [(.scalar .uint, true), (.scalar .uint, false)]⟩]',
            'events := [⟨"Set", [(.scalar .address, false), (.scalar .uint, true)]⟩]',
        ],
        "invalid later ABI or duplicate signature": [
            "methods := [readAt, setPair, { readAt with view := false }]",
            'events := [oldEvent, ⟨"Set", [(.scalar .address, false), (.scalar .uint, true)]⟩]',
        ],
    }
    for message, mutations in cases.items():
        try:
            check(["def Later.abi := { Earlier.abi with " + m + " }" for m in mutations])
        except RuntimeError as e:
            if (str(e).count("error: " + message) != len(mutations)
                    or str(e).count("error: ") != len(mutations)):
                raise
        else:
            raise AssertionError(f"accepted ABI mutations {mutations}")
    print("Fixed ABI inclusion passed and all method, event and duplicate mutations failed")


LEGACY = """import FormalEVM.DSL.Fixed.Contract
open FormalEVM DSL.Fixed DSL.Fixed.Concise
contract Legacy (s, _msg) {
  state value : Nat
  event Set(indexed uint256)
  view read() : uint256 => s.value
  external store(n : uint256) => update s { value = n } emit Set(n)
}
"""


def linked(folder):
    def build(name, source):
        path = folder / (name + ".lean")
        path.write_text(source.replace("contract Legacy", "contract " + name))
        return path.read_text(), name, up.views.run("build", path, folder / name, None)

    legacy = build("Legacy", LEGACY)
    read = "  view read() : uint256 => s.value\n"
    modern = build("Modern", LEGACY.replace(read, "").replace(
        "\n}\n", "\n" + read + "  external reset() => update s { value = 0 }\n}\n"))
    changed = build("Changed", LEGACY.replace("indexed uint256", "uint256"))

    good = folder / "Preserved.lean"
    up.certify([legacy, modern], None, good, keep_abi=True)
    assert up.ABI_CLAIM in good.read_text()
    up.views.fixed._lake("env", "lean", "--trust=0", str(good))
    original = folder / "StorageOnly.lean"
    up.certify([legacy, changed], None, original)
    assert "Timed.KeepsABI" not in original.read_text()
    bad = folder / "Rejected.lean"
    try:
        up.certify([legacy, changed], None, bad, keep_abi=True)
    except SystemExit as e:
        if "published event removed or changed" not in str(e):
            raise
    else:
        raise AssertionError("accepted a changed event index in strict mode")
    assert not bad.exists()
    print("Fixed upgrades preserve ABI on request and still accept storage-only migrations by default")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--linked", action="store_true", help="also compile and link real packages")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    up.views.fixed._lake("build", *("FormalEVM." + m for m in up.MODULES))
    check_headers()
    if args.linked:
        with TemporaryDirectory() as tmp:
            linked(Path(tmp))

"""The local verifier must regenerate each of the three runtime obligations."""
from pathlib import Path
from tempfile import TemporaryDirectory

import fixed_views as views

ROOT = Path(__file__).resolve().parents[1]
FIXED = ROOT / "examples/fixed"


def main():
    # All profiles use the same locally bound statement, including archive spelling.
    for name in ("Count", "OracleCache", "Amounts", "Schedule", "Token"):
        source = views.prelude(FIXED / f"{name}.lean")
        for inline in (False, True):
            expected, _ = views.obligations(source, name, bytes([1]), bytes([0x5f, 0x5c, 0]),
                                            remote=name == "OracleCache", inline_images=inline)
            frame = "Batch.PairFramed" if name == "Token" else "Timed.Framed"
            for goal in ("FixedEntry.Interactions", "FixedEntry.TailIndependent", frame):
                assert expected.count(goal + " ") == 1, (name, inline, goal)
    with TemporaryDirectory() as tmp:
        folder = Path(tmp) / "image"
        path = FIXED / "Count.lean"
        files = views.run("build", path, folder)
        original = files["Expected.lean"]
        for goal in ("FixedEntry.Interactions", "FixedEntry.TailIndependent", "Timed.Framed"):
            changed = "".join(line for line in original.splitlines(True) if goal not in line)
            assert changed != original
            (folder / "Expected.lean").write_text(changed)
            try:
                views.generate_package("verify", path, folder, None, path.read_text())
            except ValueError as exc:
                if "Expected.lean differs from local compilation" not in str(exc):
                    raise
            else:
                raise AssertionError(f"accepted removal of {goal}")
        (folder / "Expected.lean").write_text(original)
        assert views.run("verify", path, folder) == files
    print("Checked five Fixed statement profiles and rejected all three weakened deliveries")


if __name__ == "__main__":
    main()

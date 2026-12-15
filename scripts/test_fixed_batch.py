"""Check batching, invalidation, and fail-closed replay with a real Lake dependency."""
from pathlib import Path
from shutil import copyfile
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from backend import fixed


def main():
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        copyfile(ROOT / "lean-toolchain", root / "lean-toolchain")
        (root / "lakefile.toml").write_text('name = "batch"\n[[lean_lib]]\nname = "Book"\n')
        (root / "Book").mkdir()
        source = root / "Book/Base.lean"
        source.write_text("def value : Nat := 17\n")
        (root / "Book.lean").write_text("import Book.Base\ndef amount := value + 1\n")
        driver = root / "Exporter.lean"
        driver.write_text("def delta := 10\n")
        batch = fixed.Batch()

        @batch.plan
        def first():
            return fixed.query("Book", 'IO.println s!"[{value}]"', drivers=(driver,))

        @batch.plan
        def second():
            numbers = first()
            more = fixed.query("Book", "IO.println (amount + delta)", drivers=(driver,))
            return numbers.pop(), more

        @batch.compile
        def build():
            return second(), second()

        with patch.object(fixed, "ROOT", root), patch.object(fixed, "_lake", wraps=fixed._lake) as lake:
            def expect(x, y, *, evaluate):
                lake.reset_mock()
                assert build() == ((x, y), (x, y))
                commands = [call.args[0] for call in lake.call_args_list]
                assert commands == (["build", "env"] if evaluate else ["build"]), commands

            expect(17, 28, evaluate=True)
            expect(17, 28, evaluate=False)  # Fresh mutable input for the parser.
            source.write_text("def value : Nat := 27\n")
            expect(27, 38, evaluate=True)  # Transitive input changed, same length.
            driver.write_text("def delta := 11\n")
            expect(27, 39, evaluate=True)
            driver.write_text("def delta := missing\n")
            try:
                build()
            except RuntimeError as e:
                assert "missing" in str(e)
            else:
                raise AssertionError("failed Lean evaluation reused stale data")
            driver.write_text("def delta := 12\n")
            expect(27, 40, evaluate=True)
            with patch.object(fixed, "_traces", return_value=None):
                expect(27, 40, evaluate=True)

        first.cache_clear()
        for bad in ["fixed-1\n[27]\nfixed-0\n40", "fixed-0\n[27]\nfixed-1", "fixed-0\n[27]\nfixed-1\noops"]:
            with patch.object(fixed, "_lake", return_value=bad):
                try:
                    build()
                except ValueError:
                    pass
                else:
                    raise AssertionError("unexpected Lean output accepted")
        with patch.object(fixed, "_lake", side_effect=["", "fixed-0\n[13]\nfixed-1\n42"]):
            assert build() == ((13, 42), (13, 42))
    print("Fixed batch passed dependency, driver, order and error checks")


if __name__ == "__main__":
    main()

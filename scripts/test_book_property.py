"""Source-only issuance properties and rejection controls. No EVM process."""
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from test_source_book import SOURCE, ROOT, with_errors


def test(folder, name, text, *, success):
    path, out = folder / (name + ".hence"), folder / (name + ".lean")
    path.write_text(text)
    proc = subprocess.run([sys.executable, "-B", "scripts/hence.py", "prove", path,
                           "--conserves-supply", "--out", out], cwd=ROOT, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if not success:
        if not proc.returncode or out.exists() or "Proved for" in proc.stdout:
            raise AssertionError(proc.stdout)
        print(f"Rejected {name}", flush=True)
        return
    if proc.returncode or "Hence.SourceClaim.issuedSupply" not in proc.stdout:
        raise AssertionError(proc.stdout)
    proof = out.read_text()
    if f"def raw : List Nat := {list(path.read_bytes())}" not in proof or "import Hence.EVM." in proof:
        raise AssertionError("unbound or bytecode-dependent claim")
    print(f"Checked {name}", flush=True)


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        source = SOURCE.read_text()
        test(folder, "Token", source, success=True)
        test(folder, "Fees", with_errors(source).replace("Account", "Holder")
             .replace("external transfer(", "external send("), success=True)
        test(folder, "Unissued", source.replace("creator.balance = initial", "creator.balance = 0"),
             success=False)
        test(folder, "ExtraMint", source.replace("    dst.balance = ?", "    dst.balance += amount\n"
                                                "    supply += amount"), success=False)

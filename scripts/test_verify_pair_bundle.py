"""Exercise independent pair bundle replay and byte-exact rejection of altered output."""
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from test_fixed_pair_certificate import GRANTS
from test_pair_replay import SMALL as TICKETS
from verify_pair_bundle import compare, verify


ROOT = Path(__file__).resolve().parents[1]
SCOPE = ROOT / "examples/fixed/SharePool.calls.json"


def reject(action, reason):
    try:
        action()
    except ValueError as exc:
        assert reason in str(exc), exc
        return
    raise AssertionError(f"expected rejection for {reason}")


def mutations(folder, original, proof):
    # The same independently reproduced tree suffices for all comparison tests.
    candidate = folder / "altered"
    shutil.copytree(original, candidate)
    try:
        def check(name):
            reject(lambda: compare(original, candidate), name)

        def restore(name):
            shutil.copyfile(original / name, candidate / name)

        report = proof + ".trust.json"
        for path in original.rglob("*"):
            if path.is_file():
                name = str(path.relative_to(original))
                (candidate / name).unlink()
                check(name)
                # Modifying even the final newline of a proof or report must fail.
                (candidate / name).write_bytes(path.read_bytes() + b"\n")
                check(name)
                restore(name)
        # A self-consistent replacement proof and digest cannot select their own claims.
        replacement = b"#eval IO.println 42\n"
        (candidate / proof).write_bytes(replacement)
        audit = json.loads((candidate / report).read_bytes())
        audit["sourceProofSHA256"] = sha256(replacement).hexdigest()
        (candidate / report).write_text(json.dumps(audit))
        check(proof)
        restore(proof)
        check(report)
        restore(report)

        extra = candidate / "package/extra"
        extra.mkdir()
        check("unexpected entry")
        extra.rmdir()
        (candidate / proof).unlink()
        (candidate / proof).symlink_to(original / proof)
        check("regular file")
        (candidate / proof).unlink()
        os.mkfifo(candidate / proof)
        check("regular file")
        (candidate / proof).unlink()
        restore(proof)
        shutil.rmtree(candidate / "package")
        (candidate / "package").symlink_to(original / "package", target_is_directory=True)
        check("regular directory")
    finally:
        shutil.rmtree(candidate)


def exercise(folder, name, text, proof, profile):
    source, output = folder / f"{name}.lean", folder / name
    source.write_text(text)
    flags = ["--engine", "fixed", "--trust", "native", "--expected-calls", "100",
             "--pair-scope", SCOPE, *profile]
    subprocess.run([sys.executable, "-B", ROOT / "scripts/fem.py", "certify", source, output, *flags],
                   check=True, cwd=ROOT)
    result = subprocess.run([sys.executable, "-B", ROOT / "scripts/verify_pair_bundle.py",
                             source, output, *flags], check=True, cwd=ROOT, stdout=subprocess.PIPE, text=True)
    print(result.stdout, end="")
    assert f"Verified {name} package and {proof}" in result.stdout
    assert "Key separation covers only pairs" in result.stdout
    assert ("pinned ERC20" in result.stdout) == (proof == "RoleLink.lean")
    assert "Coverage.SupportedSeries" not in result.stdout
    reject(lambda: verify(output / "package/Expected.lean", output, pair_scope=SCOPE), "trusted inputs")
    reject(lambda: verify(source, output, pair_scope=output / "package/abi.json"), "trusted inputs")
    link = output / source.name
    link.symlink_to(source)
    reject(lambda: verify(link, output, pair_scope=SCOPE), "trusted inputs")
    link.unlink()
    mutations(folder, output, proof)


def main():
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        exercise(folder, "Grants", GRANTS, "PairScope.lean", ["--call-weight", "approve=7"])
        exercise(folder, "Tickets", TICKETS, "RoleLink.lean", ["--token", "asset", "--allow-constructor-suffix"])
    print("Both pair bundle forms rebuilt. Altered and incomplete trees rejected.")


if __name__ == "__main__":
    main()

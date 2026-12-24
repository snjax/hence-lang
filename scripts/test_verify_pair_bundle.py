"""Exercise independent pair bundle replay and byte-exact rejection of altered output."""
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

from test_fixed_pair_certificate import GRANTS
from test_pair_replay import SMALL as TICKETS
from verify_pair_bundle import compare, role_claims, verify


ROOT = Path(__file__).resolve().parents[1]
SCOPE = ROOT / "examples/fixed/SharePool.calls.json"


def reject(action, reason):
    try:
        action()
    except ValueError as exc:
        assert reason in str(exc), exc
        return
    raise AssertionError(f"expected rejection for {reason}")


def history_inputs(folder):
    history = folder / "history.json"
    history.write_text(json.dumps([{"from": f"0x{i:040x}", "value": i, "data": f"0xabcd1234{i:02x}"}
                                   for i in (2, 1)]))
    candidate = folder / "candidate"
    candidate.mkdir()
    for name in ("Token", "SharePool"):
        source = ROOT / f"examples/fixed/{name}.lean"
        for optimize in (False, True):
            with patch("fixed_certify.certify", side_effect=ValueError("stop before build")) as build:
                reject(lambda: verify(source, candidate, pair_scope=SCOPE, call_history=history,
                                      optimize=optimize), "stop before build")
            options = build.call_args.kwargs
            assert options["optimize"] is optimize
            expected = [(2, 2, bytes.fromhex("abcd123402")), (1, 1, bytes.fromhex("abcd123401"))]
            assert options["call_history"] == (expected if optimize else {"0xabcd1234": 2})
        reject(lambda: verify(source, candidate, pair_scope=SCOPE, optimize=True, compact_pairs=True),
               "--optimize cannot be combined with --compact-pairs")
        reject(lambda: verify(source, candidate, pair_scope=SCOPE, optimize=True, call_history=candidate / "log"),
               "trusted inputs")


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
    subprocess.run([sys.executable, "-B", ROOT / "scripts/hence_alpha.py", "certify", source, output, *flags],
                   check=True, cwd=ROOT)
    result = subprocess.run([sys.executable, "-B", ROOT / "scripts/verify_pair_bundle.py",
                             source, output, *flags], check=True, cwd=ROOT, stdout=subprocess.PIPE, text=True)
    print(result.stdout, end="")
    assert f"Verified {name} package and {proof}" in result.stdout
    assert "Key separation covers only pairs" in result.stdout
    assert ("pinned ERC20" in result.stdout) == (proof == "RoleLink.lean")
    assert ("Rebuilt conditional frame gas bounds" in result.stdout) == (name == "Tickets")
    assert "Coverage.SupportedSeries" not in result.stdout
    reject(lambda: verify(output / "package/Expected.lean", output, pair_scope=SCOPE), "trusted inputs")
    reject(lambda: verify(source, output, pair_scope=output / "package/abi.json"), "trusted inputs")
    reject(lambda: verify(source, output, rules=output / "package/Expected.lean"), "trusted inputs")
    link = output / source.name
    link.symlink_to(source)
    reject(lambda: verify(link, output, pair_scope=SCOPE), "trusted inputs")
    link.unlink()
    mutations(folder, output, proof)


def rule_inputs(folder):
    path = folder / "SharePool.rules"
    path.write_text((ROOT / "examples/fixed/SharePool.rules").read_text())
    tokens, distinct, products, liquidity, funded = role_claims(path, (), ())
    assert not funded
    assert tokens == ("coinX", "coinY") and distinct == (("coinX", "coinY"),)
    assert [row[0] for row in products] == ["sellX", "sellY"]
    assert [row[0] for row in liquidity] == ["seed", "add", "remove"]
    reject(lambda: role_claims(path, tokens, ()), "cannot be combined")
    reject(lambda: role_claims(path, (), distinct), "cannot be combined")
    reject(lambda: role_claims(path, (), (), products), "cannot be combined")
    reject(lambda: role_claims(path, (), (), funded=True), "cannot be combined")
    path.write_text(path.read_text() + "\nfunded\n")
    assert role_claims(path, (), ()) == (tokens, distinct, products, liquidity, True)
    assert role_claims(None, tokens, distinct, products, True) == (tokens, distinct, products, (), True)
    path.write_text("nondecreasing x*y\n")
    reject(lambda: role_claims(path, (), ()), "requires token FIELD")
    for unsupported in ["nondecreasing x*y", "post sellX x == x",
                        "sends sellY coinY.transfer(msg.sender, x)"]:
        path.write_text(f"token coinY\n{unsupported}\n")
        reject(lambda: role_claims(path, (), ()), "does not support")


def main():
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        rule_inputs(folder)
        history_inputs(folder)
        exercise(folder, "Grants", GRANTS, "PairScope.lean", ["--call-weight", "approve=7"])
        rules = folder / "Tickets.rules"
        rules.write_text("token asset\nfunded\n")
        exercise(folder, "Tickets", TICKETS, "RoleLink.lean", ["--rules", rules, "--allow-constructor-suffix"])
    print("Both pair bundle forms rebuilt. Altered and incomplete trees rejected.")


if __name__ == "__main__":
    main()

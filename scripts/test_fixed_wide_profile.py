"""Build a weighted 24-selector Fixed contract, then replay without a forecast."""
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "tests/FixedWideProfile.lean"


def exercise(folder):
    def hence(command, *options, reject=False):
        proc = subprocess.run([sys.executable, "-B", "scripts/hence_alpha.py", command, SOURCE, folder,
                               "--engine", "fixed", "--trust", "native", *options],
                              cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if reject:
            if not proc.returncode or "runtime.hex differs from local compilation" not in proc.stdout:
                raise AssertionError(proc.stdout)
        elif proc.returncode:
            raise AssertionError(proc.stdout)
        return proc.stdout

    built = hence("build", "--call-weight", "rewards=900", "--call-weight", "setRewards=99",
                "--call-weight", "0xffffffff=1")
    abi = json.loads((folder / "abi.json").read_text())
    methods = [m for m in abi if m["type"] == "function"]
    assert len(methods) == 24 and sum(m["stateMutability"] == "view" for m in methods) == 12
    assert "1000 expected calls with method weights" in built
    runtime, creation = folder / "runtime.hex", folder / "creation.hex"
    code = bytearray.fromhex(runtime.read_text())
    boot = bytes.fromhex(creation.read_text())
    assert boot.endswith(code)
    # solc --hashes: rewards() and setRewards(uint256) are last in the ABI.
    # Both should lead their collision chains. No hash mode or address is fixed.
    def destination(selector):
        branch = bytes.fromhex("5b8063" + selector + "1461")  # JUMPDEST DUP1 PUSH4 ... EQ PUSH2
        assert code.count(branch) == 1
        return code.index(branch) + len(branch)

    read, write = destination("9ec5a894"), destination("c7a29c6f")
    assert code[read:read + 2] != code[write:write + 2]
    hence("verify")
    # Keep the loader and runtime in agreement. A different valid JUMPDEST
    # is not a permitted selector permutation, even for a profiled image.
    code[read:read + 2] = code[write:write + 2]
    runtime.write_text(code.hex() + "\n")
    creation.write_text((boot[:-len(code)] + code).hex() + "\n")
    hence("verify", reject=True)
    print(built.strip())
    print("Replayed without weights. Rejected the changed rewards() destination.")


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        exercise(Path(tmp) / "package")

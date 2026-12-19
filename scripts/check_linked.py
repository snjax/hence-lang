"""Run fast linker checks, optionally recompile and replay five deployment bundles."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import release

ROOT = release.ROOT


def run(*argv):
    subprocess.run([sys.executable, "-u", *argv], cwd=ROOT, check=True)


def commands(name, target, check):
    """Each profile performs one fresh proof build, axiom audit and kernel replay."""
    mode = "--check" if check else "--out"
    if name == "TokenProxy":
        sources = ["examples/tokens/OpenToken.hence", "examples/tokens/OpenTwo.hence",
                   "--sender", "0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266"]
        proof = (["scripts/verify_token_proxy.py", *sources, target] if check else
                 ["scripts/token_proxy.py", *sources, "-o", target])
        return proof, ["bench/token_proxy.py", target, "--check", "bench/results/token-proxy.tsv"]
    if name == "Flash":
        source = "examples/flash/FullFlash.hence"
        return (["scripts/land_flash.py", source, mode, target],
                ["bench/flash_create.py", source, "--bundle", target, "--boundaries"])
    source = f"examples/pools/projects/Full{name}.hence"
    bench = "linked_stable" if name == "Stable" else "linked_liquidity"
    return (["scripts/pool_project.py", source, mode, target],
            [f"bench/{bench}.py", target])


def check_profile(name, parent, check, anvil):
    label = "Linked" + name
    target = parent / label

    def replay(folder, verify):
        proof, smoke = commands(name, folder, verify)
        run(*proof)
        if anvil:
            run(*smoke)

    if check or target.exists():
        # Lake paths in the certificates are relative to this checkout. Keep the
        # submitted directory read-only, and only give the checker a snapshot.
        files = release.linked_package(target)
        release.WORK.mkdir(exist_ok=True)
        with TemporaryDirectory(dir=release.WORK) as tmp:
            release.write_linked(Path(tmp), files)
            replay(Path(tmp), True)
        if files != release.linked_package(target):
            raise ValueError(f"Submitted {label} changed during verification")
    else:
        replay(target, False)
        files = release.linked_package(target)
    print(release.linked_evidence(label, files), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true", help="also generate fresh certified deployments")
    parser.add_argument("--check", type=Path, help="independently replay existing packages under this directory")
    parser.add_argument("--anvil", action="store_true", help="exercise each proven package on a local Cancun chain")
    parser.add_argument("--only", choices=release.PROFILES, help="limit expensive replay to one profile")
    args = parser.parse_args()
    if args.check and args.linked:
        parser.error("choose --linked or --check")
    if (args.anvil or args.only) and not (args.linked or args.check):
        parser.error("--anvil and --only require --linked or --check")
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "ELAN_TOOLCHAIN", "PYTHONPATH", "PYTHONOPTIMIZE"):
        os.environ.pop(key, None)
    for suite in ("test_link", "test_stable", "test_land_flash", "test_flash_source"):
        run(f"scripts/{suite}.py")
    print("Fast linker checks passed", flush=True)
    if args.linked or args.check:
        parent = args.check.absolute() if args.check else release.WORK
        for name in ([args.only] if args.only else release.PROFILES):
            check_profile(name, parent, args.check is not None, args.anvil)


if __name__ == "__main__":
    main()

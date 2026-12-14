"""Check an unpacked release against a trusted Git revision, including fresh Lean replay.

Run this script from an independently trusted checkout. The supplied directory
is treated as data. No code, build cache or toolchain selection is loaded from it.
The bundle cannot choose the expected revision. HEAD is the default.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import stat
import subprocess
import sys
from tempfile import TemporaryDirectory

import release


def digest(path):
    value = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            value.update(chunk)
    return value.hexdigest()


def snapshot(bundle):
    """Inventory every file, including normally ignored build/cache directories."""
    files = {}

    def visit(folder):
        if not stat.S_ISDIR(folder.lstat().st_mode):
            raise ValueError(f"Expected a regular directory: {folder}")
        for path in folder.iterdir():
            mode = path.lstat().st_mode
            name = path.relative_to(bundle).as_posix()
            if stat.S_ISDIR(mode):
                visit(path)
            elif stat.S_ISREG(mode):
                files[name] = digest(path)
            else:
                raise ValueError(f"Link or special file in release: {name}")

    visit(bundle)
    checksum = files.pop("SHA256SUMS", None)
    # release.inventory sorts Path objects. FormalEVM/x precedes FormalEVM.lean.
    table = "".join(f"{files[k]}  {k}\n" for k in sorted(files, key=Path))
    if checksum != release.sha(table.encode()):
        raise ValueError("SHA256SUMS does not cover the exact set of unpacked files")
    return files


def compare(label, actual, expected):
    for key in sorted(expected.keys() | actual.keys()):
        if key not in actual:
            raise ValueError(f"{label}: missing {key}")
        if key not in expected:
            raise ValueError(f"{label}: unexpected {key}")
        if actual[key] != expected[key]:
            raise ValueError(f"{label}: changed {key}")


def check_source(bundle, revision, files, original, *, linked=False, trusted=False, compiler_only=False):
    sources = {k: v for k, v in files.items() if not k.startswith("artifacts/")}
    compare("Git source", sources, original)
    manifest = json.loads((bundle / "artifacts/manifest.json").read_bytes())
    if not isinstance(manifest, dict) or manifest.get("commit") != revision:
        raise ValueError("Release commit differs from the selected revision")
    if ("linked" in manifest) != linked:
        raise ValueError("Release profile differs from the selected --linked mode")
    if ("trusted" in manifest) != trusted:
        raise ValueError("Release profile differs from the selected --trusted mode")
    if ("compilerOnly" in manifest) != compiler_only or (compiler_only and (
            manifest["compilerOnly"] is not True or linked or not trusted)):
        raise ValueError("Release profile differs from the selected --compiler-only mode")


def verify(bundle, ref, *, linked=False, trusted=False, compiler_only=False):
    root = release.ROOT
    revision = release.capture(root, "git", "rev-parse", "--verify", "--end-of-options", ref + "^{commit}")
    files = snapshot(bundle)
    print(f"Checking {len(files)} files against {revision}", flush=True)
    release.WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=release.WORK) as folder:
        temp = Path(folder)
        source = temp / ("formal-evm-" + revision[:12])
        source.mkdir()
        # Only extract a local, explicitly selected commit in a fresh directory.
        subprocess.run(["git", "archive", "-o", temp / "src.tar", revision], cwd=root, check=True)
        subprocess.run(["tar", "-xf", temp / "src.tar", "-C", source], check=True)
        check_source(bundle, revision, files, release.inventory(source), linked=linked,
                     trusted=trusted, compiler_only=compiler_only)
        # Use the selected revision's archive format and its own proof suite.
        pinned = runpy.run_path(str(source / "scripts/release.py"))
        if linked and "export_linked" not in pinned:
            raise ValueError("This revision does not support linked releases")
        if trusted:
            if "build_artifacts" not in pinned:
                raise ValueError("This revision does not support trusted releases")
            pinned["build_artifacts"](source, revision, linked=linked, trusted=True, compiler_only=compiler_only)
        else:
            options = {"linked": True} if linked else {}
            evidence = pinned["verify_source"](source, **options)
            pinned["export"](source, source / "artifacts", revision, evidence, **options)
        compare("Rebuilt release", files, release.inventory(source))
        if not compiler_only:
            release.offline_reports(source)
        compare("Release changed during verification", snapshot(bundle), files)
    print(f"Verified {revision} including Lean replay, bytecode and ABI"
          + (", solver controls" if trusted else "") + ("" if compiler_only else ", benchmark tables"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="unpacked directory containing SHA256SUMS")
    parser.add_argument("--revision", default="HEAD", help="independently trusted local Git revision")
    args = release.profiles(parser)
    # Check and replay only locally built modules.
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "ELAN_TOOLCHAIN", "PYTHONPATH", "PYTHONOPTIMIZE"):
        os.environ.pop(key, None)
    try:
        verify(args.directory.absolute(), args.revision, linked=args.linked,
               trusted=args.trusted, compiler_only=args.compiler_only)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        raise SystemExit(f"Verification failed: {error}") from error


if __name__ == "__main__":
    main()

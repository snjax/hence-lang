"""Fast release controls on a SharePool package. No proof or code is loaded from it."""
import argparse
import json
from copy import deepcopy
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

import release
import verify_release as verifier


def exercise(folder):
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        src = root / release.SHARE_POOL_SOURCE
        src.parent.mkdir(parents=True)
        shutil.copyfile(release.ROOT / release.SHARE_POOL_SOURCE, src)
        package = root / "artifacts/SharePool"
        record = release.share_pool_record(folder, release.ROOT)
        shutil.copytree(folder, package)
        version = release.TRUSTED_FORMAT
        pinned = dict(TRUSTED_FORMAT=version, SHARE_POOL_FORMAT=release.SHARE_POOL_FORMAT)
        manifest = dict(compilerOnly=True, scope=release.COMPILER_SCOPES[version] + release.SHARE_POOL_SCOPE,
                        sharePool=record)

        def check(data, profile=pinned):
            files = release.inventory(root)
            return verifier.share_pool_profile(root, files, profile, data)

        if "SharePool" not in check(manifest):
            raise AssertionError("Missing SharePool coverage")
        count = 0

        def reject(data, profile=pinned):
            nonlocal count
            try:
                check(data, profile)
            except ValueError:
                count += 1
                return
            raise AssertionError("Accepted modified SharePool package")

        reject(dict(compilerOnly=True))
        reject(dict(manifest, compilerOnly=False))
        reject(manifest, {"TRUSTED_FORMAT": version})
        for key in ("format", "assumptions", "history", "facts", "requires", "sourceSHA256", "files"):
            changed = deepcopy(manifest)
            del changed["sharePool"][key]
            reject(changed)

        def mutate(name, change):
            path = package / name
            before = path.read_text()
            try:
                after = change(before)
                if after == before:
                    raise AssertionError(f"No change to {name}")
                if after is None:
                    path.unlink()
                else:
                    path.write_text(after)
                # Give the attacker fresh checksums in both inventories.
                changed = deepcopy(manifest)
                changed["sharePool"]["files"] = release.inventory(package)
                reject(changed)
            finally:
                path.write_text(before)

        def replace(name, old, new):
            mutate(name, lambda text: text.replace(old, new, 1))

        for name in record["files"]:
            mutate(name, lambda _: None)
        for key in ("LP.Separate", "PairHistory.Covers", "Coverage.SupportedSeries"):
            def weaken(text):
                data = json.loads(text)
                data["requires"].remove(key)
                return json.dumps(data, sort_keys=True, indent=2) + "\n"

            mutate("assumptions.json", weaken)
            changed = deepcopy(manifest)
            changed["sharePool"]["requires"].remove(key)
            reject(changed)
        for old, new in (("abi-only", "certified"), ("true-only", "any"), ("PairHistory.Total", "Timed.Total"),
                         ("Distinct ordered", "Arbitrary ordered"), ("transferFrom(", "transfer("),
                         ("quoteY", "quoteX"), ("sellY", "sellX")):
            replace("assumptions.json", old, new)
        for old, new in (("Batch.PairHistory.Total", "True ∨ Batch.PairHistory.Total"),
                         ("Batch.PairCertificate", "True ∨ Batch.PairCertificate"),
                         ("p.allowSuffix = false", "p.allowSuffix = true"),
                         ("limits[owner, msg.sender]", "limits[msg.sender, owner]")):
            replace("Expected.lean", old, new)
        replace("Request.lean", "FixedRequest.certified.total", "by trivial")
        replace("Certificate.lean", "pairWriteIds : List Nat := [4, 5]", "pairWriteIds : List Nat := [4]")
        replace("Certificate.lean", "pairReadIds : List Nat := [2]", "pairReadIds : List Nat := []")
        replace("abi.json", '"allowance"', '"balanceOf"')
        replace("trust.json", ".pairQueries.", ".other.")
        replace("trust.json", "PairRead.check", "Other.check")
        replace("trust.json", '"native_decide"', '"unknown"')
        mutate("runtime.hex", lambda text: "01" + text)
        mutate("creation.hex", lambda text: "01" + text)
        check(manifest)
        print(f"SharePool scoped history and ABI-only conditions checked, {count} mutations rejected.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path)
    exercise(parser.parse_args().package)

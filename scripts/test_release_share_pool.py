"""Fast release controls on a SharePool package. No proof or code is loaded from it."""
import argparse
import json
import re
from copy import deepcopy
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

import release
import verify_release as verifier


def without_claim(text, name):
    return re.sub(rf"Batch\.PairHistory\.{name} .*? ∧\n    ", "", text, count=1, flags=re.S)


def exercise(folder, *, callbacks=False):
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        src = root / release.SHARE_POOL_SOURCE
        src.parent.mkdir(parents=True)
        shutil.copyfile(release.ROOT / release.SHARE_POOL_SOURCE, src)
        package = root / "artifacts/SharePool"
        record = release.share_pool_record(folder, release.ROOT, callbacks=callbacks)
        shutil.copytree(folder, package)
        version = release.TRUSTED_FORMAT
        pinned = dict(TRUSTED_FORMAT=version, SHARE_POOL_FORMAT=1)
        manifest = dict(compilerOnly=True, scope=release.COMPILER_SCOPES[version] + release.SHARE_POOL_SCOPE,
                        sharePool=record)

        def check(data, profile=pinned):
            # v3 only ships the client inside the linked release. Its full
            # manifest, revision and scope are checked by exercise_linked.
            if callbacks:
                if data["sharePool"] != release.share_pool_record(package, root, callbacks=True):
                    raise ValueError("Mismatched SharePool client")
                return "SharePool"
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

        if not callbacks:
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
        if callbacks:
            replace("assumptions.json", "PairHistory.Callbacks", "PairHistory.Total")
            replace("Expected.lean", "Batch.PairHistory.Callbacks", "True ∨ Batch.PairHistory.Callbacks")
            mutate("Expected.lean", lambda text: without_claim(text, "Callbacks"))
            replace("Request.lean", "IR.Auto.Batch.PairHistory.Total.reentry (FixedRequest.certified.total), ", "")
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


def exercise_linked(folder, extension=3):
    import share_pool_bundle

    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        for name in (release.SHARE_POOL_SOURCE, release.SHARE_POOL_RULES,
                     release.SHARE_POOL_REQUESTS, *release.TOKEN_IMAGES):
            dest = root / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(release.ROOT / name, dest)
        bundle = root / "artifacts/SharePool"
        shutil.copytree(folder, bundle)
        proof = bundle / "RoleLink.lean"
        audit = bundle / "RoleLink.lean.trust.json"
        rules, requests = root / release.SHARE_POOL_RULES, root / release.SHARE_POOL_REQUESTS
        version = release.TRUSTED_FORMAT
        pinned = dict(TRUSTED_FORMAT=version, SHARE_POOL_FORMAT=extension)
        scope = release.COMPILER_SCOPES[version]
        record = share_pool_bundle.record(bundle, root, version=extension)
        manifest = dict(compilerOnly=True, scope=scope + release.SHARE_POOL_SCOPES[extension], sharePool=record)
        if (record["format"] != extension or record["profile"] != "certified-tokens"
                or record["history"] != "PairHistory.DialogueSeries"
                or record["requires"] != ["PairHistory.Covers", "Remote.pins", "initial token representation",
                                          "separated token keys"]
                or record["rulesSHA256"] != verifier.digest(rules)
                or record["requestsSHA256"] != verifier.digest(requests)):
            raise AssertionError("Missing linked SharePool guarantees")

        def check(data, profile=pinned):
            return verifier.share_pool_profile(root, release.inventory(root), profile, data)

        if "SharePool" not in check(manifest):
            raise AssertionError("Missing linked SharePool coverage")
        count = 0

        def reject(label, data, profile=pinned):
            nonlocal count
            try:
                check(data, profile)
            except ValueError:
                count += 1
                return
            raise AssertionError(f"Accepted linked SharePool mutation {label}")

        reject("unpinned", manifest, {"TRUSTED_FORMAT": version})
        reject("v1 revision", manifest, dict(pinned, SHARE_POOL_FORMAT=1))
        reject("v1 scope", dict(manifest, scope=scope + release.SHARE_POOL_SCOPE))
        reject("v1 format", dict(manifest, sharePool=dict(record, format=1)))
        if extension == 3:
            if (record.get("callbacks") != "PairHistory.RoleCallbacks"
                    or record["client"].get("callbacks") != "PairHistory.Callbacks"):
                raise AssertionError("Missing SharePool callback guarantees")
            for part in ("client", "sharePool"):
                changed = deepcopy(manifest)
                parent = changed if part == "sharePool" else changed["sharePool"]
                del parent[part]["callbacks"]
                reject(f"missing {part} callbacks", changed)
            stale = deepcopy(manifest)
            stale["scope"] = scope + release.SHARE_POOL_LINKED_SCOPE
            stale["sharePool"]["format"] = 2
            del stale["sharePool"]["callbacks"], stale["sharePool"]["client"]["callbacks"]
            reject("v2 downgrade", stale)
            reject("v3 files presented as v2", stale, dict(pinned, SHARE_POOL_FORMAT=2))
        elif "callbacks" in record or "callbacks" in record["client"]:
            raise AssertionError("Unexpected callback metadata in legacy release")
        for key in ("profile", "history", "requires", "assumptions", "facts", "rulesSHA256", "requestsSHA256"):
            changed = deepcopy(manifest)
            del changed["sharePool"][key]
            reject(key, changed)
        for i, key in enumerate(record["requires"]):
            changed = deepcopy(manifest)
            del changed["sharePool"]["requires"][i]
            reject(key, changed)

        def mutate(path, data, label):
            original = path.read_bytes() if path.exists() else None
            if data == original:
                raise AssertionError(f"No change to {path} for {label}")
            report = audit.read_bytes()
            try:
                if data is None:
                    path.unlink()
                else:
                    path.write_bytes(data)
                # Recompute every digest so stale bookkeeping cannot mask a weakened proof.
                changed = deepcopy(manifest)
                if path == proof and data is not None:
                    refreshed = dict(json.loads(report), sourceProofSHA256=verifier.digest(proof))
                    audit.write_text(json.dumps(refreshed, sort_keys=True, indent=2) + "\n")
                for src, key in ((rules, "rulesSHA256"), (requests, "requestsSHA256")):
                    if path == src:
                        changed["sharePool"][key] = verifier.digest(src)
                if path.name in changed["sharePool"]["tokenImages"]:
                    changed["sharePool"]["tokenImages"][path.name] = verifier.digest(path)
                changed["sharePool"]["files"] = release.inventory(bundle)
                reject(label, changed)
            finally:
                if original is None:
                    path.unlink()
                else:
                    path.write_bytes(original)
                audit.write_bytes(report)

        def replace(path, old, new):
            mutate(path, path.read_text().replace(old, new, 1).encode(), old)

        for path in (proof, audit):
            mutate(path, None, path.name)
        for path in (bundle, bundle / "package"):
            mutate(path / "extra.lean", b"extra", str(path))
        for old, new in (
            ("theorem delivered : RoleDelivery", "theorem delivered : True"),
            ("Batch.PairHistory.DialogueSeries", "True ∨ Batch.PairHistory.DialogueSeries"),
            ("Timed.DeployedApart", "True ∨ Timed.DeployedApart"),
            ("TokenPeer.Effects role1", "TokenPeer.Effects role0"),
            ("Token.Implements tokenBody ∧", ""),
            ("Batch.PairHistory.ProductHistory", "True ∨ Batch.PairHistory.ProductHistory"),
            ("State.coinY 997 1000 ∧", "State.coinY 995 1000 ∧"),
            ("State.coinX 997 1000 ∧", "State.coinX 995 1000 ∧"),
            ("Batch.PairHistory.SeedHistory", "True ∨ Batch.PairHistory.SeedHistory"),
            ('"addLiquidity" .add', '"addLiquidity" .remove'),
            ('"removeLiquidity" .remove', '"removeLiquidity" .add'),
            ("Batch.PairScope.Covered", "True ∨ Batch.PairScope.Covered"),
            ("reads writes scopeInputs ∧", "reads writes [] ∧"),
            ("p.allowSuffix = false ∧", "p.allowSuffix = true ∧"),
            ("FixedRequest.certified.dialogueSeries", "FixedRequest.certified.withRoles"),
            ("(by rfl) product1,", "(by rfl) product0,"),
            ("(by rfl) liquidity2,", "(by rfl) liquidity1,"),
            ("covered, FixedRequest.certified.productHistory", "FixedRequest.certified.productHistory"),
        ):
            replace(proof, old, new)
        if extension == 3:
            for claim in ("Callbacks", "RoleCallbacks"):
                label = "Batch.PairHistory." + claim
                replace(proof, label, "True ∨ " + label)
                mutate(proof, without_claim(proof.read_text(), claim).encode(), "omit " + claim)
            witness = ("IR.Auto.Batch.PairHistory.WithRoles.reentry "
                       "(FixedRequest.certified.withRoles fixed routed providers),\n    ")
            replace(proof, witness, "")
            # Removing both proposition and proof leaves the prior, weaker role theorem.
            weakened = without_claim(proof.read_text(), "RoleCallbacks").replace(witness, "", 1)
            mutate(proof, weakened.encode(), "omit callback claim and proof together")
        report = json.loads(audit.read_bytes())
        report["additional"][-1]["provider"] = "z3"
        mutate(audit, (json.dumps(report, sort_keys=True, indent=2) + "\n").encode(), "wrong provider")
        replace(audit, verifier.digest(proof), "0" * 64)
        replace(audit, "RoleLink.covered", "RoleLink.unchecked")
        replace(rules, "997 1000", "995 1000")
        replace(rules, "liquidity remove", "liquidity add")
        rows = json.loads(requests.read_bytes())
        mutate(requests, (json.dumps(rows[:-1], indent=2) + "\n").encode(), "shorter scope")
        # Keep the number of requests and the ABI layout unchanged.
        for field in ("from", "data"):
            changed = deepcopy(rows)
            approval = next(r for r in changed if r["data"].startswith("0x095ea7b3"))
            old = approval[field]
            # Mutate the spender address in calldata, preserving the amount.
            i = len(old) - 1 if field == "from" else 10 + 64 - 1
            approval[field] = old[:i] + ("1" if old[i] == "0" else "0") + old[i+1:]
            mutate(requests, (json.dumps(changed, indent=2) + "\n").encode(), f"approval {field}")
        for image in release.TOKEN_IMAGES:
            raw = (root / image).read_bytes()
            mutate(root / image, (b"00" if raw[:2] != b"00" else b"01") + raw[2:], image)
        check(manifest)

        if extension == 2:
            # Even a genuine v1 artifact cannot replace the pinned v2 profile.
            shutil.rmtree(bundle)
            shutil.copytree(folder / "package", bundle)
            legacy = dict(manifest, scope=scope + release.SHARE_POOL_SCOPE,
                          sharePool=release.share_pool_record(bundle, root))
            check(legacy, dict(pinned, SHARE_POOL_FORMAT=1))
            reject("full downgrade", legacy)
        print(f"SharePool token-linked histories checked, {count} mutations rejected.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path)
    parser.add_argument("--linked", action="store_true", help="check a linked bundle and its client package")
    parser.add_argument("--legacy", action="store_true", help="test a historical v2 bundle with --linked")
    args = parser.parse_args()
    if args.legacy and not args.linked:
        parser.error("--legacy requires --linked")
    exercise(args.package / "package" if args.linked else args.package, callbacks=args.linked and not args.legacy)
    if args.linked:
        exercise_linked(args.package, 2 if args.legacy else 3)

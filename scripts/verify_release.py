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


def compiler_scope(bundle, pinned):
    scope = release.COMPILER_SCOPES[pinned["TRUSTED_FORMAT"]]
    scope += release.SHARE_POOL_SCOPES.get(release.share_pool_format(pinned), "")
    scope += release.MARKET_PROJECT_SCOPES.get(release.market_project_format(pinned, bundle), "")
    return scope


def market_project_profile(bundle, files, pinned, manifest):
    version = release.market_project_format(pinned, bundle) if manifest.get("compilerOnly") is True else 0
    for spec in set(release.MARKET_PROJECT_SOURCES.values()):
        if spec != release.MARKET_PROJECT_SOURCES.get(version) and (bundle / "artifacts" / Path(spec).stem).exists():
            raise ValueError(f"Unexpected {Path(spec).stem} extension")
    if not version:
        if "marketProject" in manifest:
            raise ValueError("Unexpected market project extension")
        return ""
    name = Path(release.MARKET_PROJECT_SOURCES[version]).stem
    record = manifest.get("marketProject")
    if not isinstance(record, dict) or manifest.get("scope") != compiler_scope(bundle, pinned):
        raise ValueError(f"Missing or mismatched {name} compiler coverage")
    prefix = f"artifacts/{name}/"
    if {k[len(prefix):]: v for k, v in files.items() if k.startswith(prefix)} != record.get("files"):
        raise ValueError(f"Mismatched {name} inventory")
    expected = release.market_project_record(bundle / prefix, bundle, version)
    if json.dumps(record, sort_keys=True) != json.dumps(expected, sort_keys=True):
        raise ValueError(f"Mismatched {name} dependencies, inputs or bytecode")
    if version == 1:
        return ", profiled LiquidityMarket with interleaved token calls"
    if version >= 4:
        return ", LiquidityMarket with symbolic deployments, general settlement and two checked receipt histories"
    if version >= 3:
        return ", LiquidityMarket with symbolic deployments, admitted requests and two checked receipt histories"
    return ", LiquidityMarket with interleaved token calls and two receipt and gas replays"


def share_pool_profile(bundle, files, pinned, manifest):
    """Only the pinned compiler-only profile requires the extra history package."""
    folder = bundle / "artifacts/SharePool"
    version = release.share_pool_format(pinned) if manifest.get("compilerOnly") is True else 0
    if not version:
        if "sharePool" in manifest or folder.exists():
            raise ValueError("Unexpected SharePool extension")
        return ""
    record = manifest.get("sharePool")
    history, profile = ("PairHistory.Total", "abi-only") if version == 1 else (
        "PairHistory.DialogueSeries", "certified-tokens")
    scope = compiler_scope(bundle, pinned)
    if (not isinstance(record, dict) or type(record.get("format")) is not int or record["format"] != version
            or manifest.get("scope") != scope or record.get("history") != history or record.get("profile") != profile
            or not isinstance(record.get("requires"), list)):
        raise ValueError("Missing or mismatched SharePool compiler coverage")
    if version == 3 and (record.get("callbacks") != "PairHistory.RoleCallbacks"
                         or not isinstance(record.get("client"), dict)
                         or record["client"].get("callbacks") != "PairHistory.Callbacks"):
        raise ValueError("Missing SharePool callback guarantees")
    prefix = "artifacts/SharePool/"
    indexed = {k[len(prefix):]: v for k, v in files.items() if k.startswith(prefix)}
    if indexed != record.get("files"):
        raise ValueError("Mismatched SharePool inventory")
    expected = release.share_pool_artifact(folder, bundle, version)
    if json.dumps(record, sort_keys=True) != json.dumps(expected, sort_keys=True):
        raise ValueError("Mismatched SharePool assumptions, dependencies or bytecode")
    if version == 1:
        return ", scoped SharePool histories with ABI-only external calls"
    suffix = ", callback isolation" if version == 3 else ""
    return ", scoped SharePool dialogues with certified tokens, swap and liquidity bounds" + suffix


def trusted_profile(bundle, files, pinned):
    """Fast format and coverage checks before the independent, full rebuild.

    Only the selected Git revision chooses the profile. Neither the format
    number nor the files supplied by the archive can lower its requirements.
    """
    version = pinned.get("TRUSTED_FORMAT", 1)
    manifest = json.loads((bundle / "artifacts/manifest.json").read_bytes())
    outer = manifest["trusted"]
    path = "Trusted/manifest.json"
    checks = json.loads((bundle / "artifacts" / path).read_bytes())
    if (not isinstance(outer, dict) or not isinstance(checks, dict)
            or outer.get("checks") != path or outer.get("sha256") != files["artifacts/" + path]):
        raise ValueError("Trusted manifest reference or digest differs")
    extra_scope = share_pool_profile(bundle, files, pinned, manifest)
    extra_scope += market_project_profile(bundle, files, pinned, manifest)
    cases = checks.get("composition", {})
    if not isinstance(cases, dict):
        raise ValueError("Invalid trusted composition table")
    if version == 1:
        if "format" in outer or "format" in checks or "CertifiedPeer" in cases:
            raise ValueError("Expected unversioned trusted v1")
        return "trusted v1 (legacy, no certified peer check)"
    if version not in (2, *release.FIXED_BY_VERSION) or any(
            type(m.get("format")) is not int or m["format"] != version for m in (outer, checks)):
        raise ValueError(f"Expected trusted v{version}")
    case = cases.get("CertifiedPeer")
    base = "artifacts/Trusted/"
    peer = "CertifiedPeer/"
    indexed = {name[len(base):]: digest for name, digest in files.items() if name.startswith(base + peer)}
    if not isinstance(case, dict) or case.get("files") != indexed:
        raise ValueError("Missing or mismatched certified peer file inventory")
    for name in ("Matching.fem", "Quotes.fem", "linked/assumptions.json", "linked/Certificate.lean",
                 "approved/AutoProof.lean", "linked/trust.json", "approved/trust.json",
                 "approved/runtime.hex", "linked/runtime.hex", "approved/creation.hex", "linked/creation.hex"):
        if peer + name not in indexed:
            raise ValueError(f"Missing certified peer file {name}")
    conditions = json.loads((bundle / base / peer / "linked/assumptions.json").read_bytes())
    if not isinstance(conditions, dict) or case.get("conditions") != conditions or not conditions.get("assumptions"):
        raise ValueError("Missing or changed certified peer assumptions")
    if version >= 3:
        fixed = checks.get("fixed", {})
        expected = release.FIXED_BY_VERSION[version]
        cfg = release.Market(version)
        if not isinstance(fixed, dict) or set(fixed) != expected:
            raise ValueError("Missing Fixed coverage")
        for label, record in fixed.items():
            prefix = base + label + "/"
            indexed = {k[len(prefix):]: v for k, v in files.items() if k.startswith(prefix)}
            required = {"Certificate.lean", "Expected.lean", "Request.lean", "abi.json",
                        "runtime.hex", "creation.hex", "trust.json"}
            if label in (release.FIXED_LINK[0], release.TOKEN_CLIENT, release.ROLES_CLIENT, cfg.client):
                required.add("assumptions.json")
            if (not isinstance(record, dict) or record.get("files") != indexed or
                    record.get("policy") != label.split("-")[1] or
                    record.get("theorem") != "FormalEVM.Request.delivered" or set(indexed) != required):
                raise ValueError(f"Invalid Fixed inventory for {label}")
        if version == 3:
            return "trusted v3 including Fixed histories, certified peer and explicit dependencies"
        link = cases.get("FixedLink")
        indexed = {k[len(base):]: v for k, v in files.items() if k.startswith(base + "FixedLink/")}
        if (not isinstance(link, dict) or link.get("files") != indexed or
                set(indexed) != {"FixedLink/FixedLink.lean", "FixedLink/FixedLink.lean.trust.json"}):
            raise ValueError("Invalid Fixed link inventory")
        if link != release.fixed_link_record(bundle / base):
            raise ValueError("Mismatched Fixed link, provider or assumptions")
        if version == 4:
            return "trusted v4 including Fixed histories, certified peer and linked Fixed getter"
        assumed = cases.get("FixedAssumed")
        indexed = {k[len(base):]: v for k, v in files.items() if k.startswith(base + "FixedAssumed/")}
        required = {release.FIXED_ASSUMED + ext for ext in ("", ".assumptions.json", ".trust.json")}
        if not isinstance(assumed, dict) or assumed.get("files") != indexed or set(indexed) != required:
            raise ValueError("Invalid conditional Fixed inventory")
        expected = release.fixed_assumed_record(bundle / base)
        if json.dumps(assumed, sort_keys=True) != json.dumps(expected, sort_keys=True):
            raise ValueError("Mismatched conditional Fixed bound, client or assumptions")
        if version == 5:
            return "trusted v5 including Fixed histories, certified peer, linked getter and conditional Fixed bound"
        token = cases.get("TokenLink")
        indexed = {k[len(base):]: v for k, v in files.items() if k.startswith(base + "TokenLink/")}
        required = {release.TOKEN_LINK, release.TOKEN_LINK + ".trust.json"}
        if not isinstance(token, dict) or token.get("files") != indexed or set(indexed) != required:
            raise ValueError("Invalid certified token link inventory")
        # v6 predates the canonical CALL signature field in some revisions.
        # Only the independently selected Git revision determines its form.
        if version == 6:
            expected = pinned["fixed_token_record"](bundle / base, bundle)
        else:
            expected = release.fixed_token_record(bundle / base, bundle, version)
        client = fixed[release.TOKEN_CLIENT]
        # Two token obligations and, from v14, four schedule equalities.
        standalone = {"native_decide": expected["facts"]["native_decide"] - (6 if version >= 14 else 2)}
        if (client.get("source") != release.TOKEN_SOURCE or
                json.dumps(client.get("facts"), sort_keys=True) != json.dumps(standalone, sort_keys=True) or
                json.dumps(token, sort_keys=True) != json.dumps(expected, sort_keys=True)):
            raise ValueError("Mismatched certified token link, client or assumptions")
        if version >= 7:
            product = cases.get("Product")
            indexed = {k[len(base+"Product/"):]: v for k, v in files.items() if k.startswith(base+"Product/")}
            if not isinstance(product, dict) or product.get("files") != indexed:
                raise ValueError("Missing Product certificate inventory")
            expected = release.product_record(bundle / base, bundle, version)
            if json.dumps(product, sort_keys=True) != json.dumps(expected, sort_keys=True):
                raise ValueError("Mismatched Product claims, code or assumptions")
            if version >= 15:
                roles = cases.get("FixedRoles")
                indexed = {k[len(base):]: v for k, v in files.items() if k.startswith(base + "FixedRoles/")}
                required = {release.ROLES_PROOF, release.ROLES_PROOF + ".trust.json"}
                if (not isinstance(roles, dict) or roles.get("files") != indexed or set(indexed) != required
                        or fixed[release.ROLES_CLIENT].get("source") != release.ROLES_SOURCE):
                    raise ValueError("Invalid mixed role inventory")
                expected = release.fixed_roles_record(bundle / base, bundle)
                if json.dumps(roles, sort_keys=True) != json.dumps(expected, sort_keys=True):
                    raise ValueError("Mismatched mixed roles, dependencies or image hashes")
                if version == 15:
                    return "trusted v15 including mixed provider roles and observed child state transitions"
                market = cases.get(cfg.name)
                indexed = {k[len(base):]: v for k, v in files.items() if k.startswith(base + cfg.name + "/")}
                required = {cfg.proof, cfg.proof + ".trust.json"}
                client = fixed[cfg.client]
                if (not isinstance(market, dict) or market.get("files") != indexed or set(indexed) != required
                        or client.get("source") != cfg.source):
                    raise ValueError(f"Invalid {cfg.name} inventory")
                expected = release.measured_market_record(bundle / base, bundle, version)
                if (json.dumps(client.get("facts"), sort_keys=True) != json.dumps(expected["clientFacts"], sort_keys=True)
                        or json.dumps(market, sort_keys=True) != json.dumps(expected, sort_keys=True)):
                    raise ValueError(f"Mismatched {cfg.name} history, dependencies or images")
                pools = release.liquidity_pools(version)
                if pools:
                    for name in pools:
                        indexed = {k[len(base):]: v for k, v in files.items() if k.startswith(base + name + "/")}
                        release.check_liquidity(bundle / base, bundle, cases, name, indexed)
                    markets = ", ".join((cfg.name, *pools[:-1])) + " and " + pools[-1]
                    return (f"trusted v{version} including {markets}, "
                            "token and dialogue histories, funded swaps and liquidity rounding" + extra_scope)
                if cfg.distinct:
                    extra = ", sender separation on success" if cfg.sender_on_success else ""
                    if cfg.funded:
                        extra += ", client frame gas bounds"
                    return (f"trusted v{version} including {cfg.name} token history, dialogue, "
                            f"product bounds{extra} and DeployedApart")
                if version == 17:
                    return "trusted v17 including MeasuredMarket token history, DSL dialogues and both product bounds"
                return "trusted v16 including MeasuredMarket interleaved ERC20 reads, transfers and token history"
            if version == 14:
                return "trusted v14 including ERC20 method gas bounds at client frame entry"
            if version == 13:
                return "trusted v13 including independent Product rules and conditional ERC20 effects and reads"
            if version == 12:
                return "trusted v12 including conditional ERC20 balances and read values for NoSends methods"
            if version == 11:
                return "trusted v11 including all mutable ERC20 requests and conditional final tracked balances"
            if version == 10:
                return "trusted v10 including ordered ERC20 effects under initial token state and key assumptions"
            if version == 9:
                return "trusted v9 including ordered ERC20 calls, exchange inputs, reserve limits and rounding bounds"
            if version == 8:
                return "trusted v8 including ERC20 calls, exchange inputs, reserve limits and rounding bounds"
            return "trusted v7 including Fixed, certified peers, token calls and two exchange rounding bounds"
        return "trusted v6 including Fixed histories, certified peer, getter, conditional bound and ERC20 link"
    return "trusted v2 including certified peer, trust facts and conditional guarantees"


def rebuild_trusted(source, revision, pinned, *, linked, compiler_only):
    if compiler_only and release.share_pool_format(pinned) in (1, 2):
        # A legacy driver imports its generators by name, without passing the
        # callbacks flag. runpy alone would reuse the verifier's cached v3
        # modules. Use only scripts from the independently extracted Git tree.
        subprocess.run([sys.executable, "-I", "-B", "-c",
                        "import sys; from pathlib import Path; "
                        "sys.path.insert(0, str(Path.cwd() / 'scripts')); import release; "
                        "release.build_artifacts(Path.cwd(), sys.argv[1], linked=sys.argv[2] == '1', "
                        "trusted=True, compiler_only=True)", revision, "1" if linked else "0"],
                       cwd=source, check=True)
    else:
        pinned["build_artifacts"](source, revision, linked=linked, trusted=True, compiler_only=compiler_only)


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
            description = trusted_profile(bundle, files, pinned)
        with release.bench_tools(source, compiler_only=compiler_only):
            if trusted:
                rebuild_trusted(source, revision, pinned, linked=linked, compiler_only=compiler_only)
            else:
                options = {"linked": True} if linked else {}
                evidence = pinned["verify_source"](source, **options)
                pinned["export"](source, source / "artifacts", revision, evidence, **options)
        compare("Rebuilt release", files, release.inventory(source))
        if not compiler_only:
            release.offline_reports(source)
        compare("Release changed during verification", snapshot(bundle), files)
        if trusted and pinned.get("TRUSTED_FORMAT") in (2, *release.FIXED_BY_VERSION):
            # Report conditions only from the independently reconstructed artifact.
            if compiler_only and release.share_pool_format(pinned):
                pool = json.loads((source / "artifacts/manifest.json").read_bytes())["sharePool"]
                print("SharePool", pool["history"], pool["profile"], pool["facts"], *pool["requires"])
                if "callbacks" in pool:
                    print("Callback guarantees", pool["client"]["callbacks"], pool["callbacks"])
                print("Assumptions", *pool["assumptions"], sep="\n  ")
            if compiler_only and release.market_project_format(pinned, source):
                project = json.loads((source / "artifacts/manifest.json").read_bytes())["marketProject"]
                print(Path(project["source"]).stem, project["theorem"], project["facts"], project["obligations"])
                for i, row in enumerate(project["project"].get("history", {}).get("replays", [])):
                    print(f"Trace {i} verified {row['transactions']} receipts, {row['nested']} children "
                          f"and {row['gasUsed']} gas, including deployment.")
                print("Assumptions", *project["assumptions"], sep="\n  ")
            checks = json.loads((source / "artifacts/Trusted/manifest.json").read_bytes())
            peer = checks["composition"]["CertifiedPeer"]
            conditions = peer["conditions"]
            print(f'Certified peer {conditions["peer"]} at {conditions["target"]}, '
                  f'additional dependencies {peer["facts"]}')
            print("Assumptions", *conditions["assumptions"], sep="\n  ")
            print(conditions["availability"])
            if checks["format"] >= 4:
                link = checks["composition"]["FixedLink"]
                print(f'Fixed {link["client"]} with {link["peer"]}, runtime SHA256 {link["peerRuntimeSha256"]}, '
                      f'additional dependencies {link["facts"]}')
                print("Assumptions", *link["assumptions"], sep="\n  ")
                print(link["availability"])
            if checks["format"] >= 5:
                assumed = checks["composition"]["FixedAssumed"]
                bound = assumed["conditions"]
                print(f'Conditional Fixed {assumed["client"]}, {bound["expression"]} <= {bound["maximum"]}, '
                      f'{bound["scope"]}, requires {assumed["clientAssumptions"]["requires"]}, '
                      f'additional dependencies {assumed["facts"]}')
                for law in bound["assumptions"]:
                    print(f'  ASSUMED {law["signature"]} <= {law["maximum"]} on {law["reply"]} replies, '
                          f'target {law["target"]}, arguments {law["arguments"]}')
                print(assumed["availability"])
            if checks["format"] >= 6:
                token = checks["composition"]["TokenLink"]
                print(f'Fixed {token["client"]} with certified ERC20, additional dependencies {token["facts"]}')
                for label in ("client", "peer"):
                    print(f'  {label} SHA256 creation {token[label+"CreationSha256"]}, '
                          f'runtime {token[label+"RuntimeSha256"]}')
                print("Assumptions", *token["assumptions"], sep="\n  ")
                print(token["availability"])
            if checks["format"] >= 7:
                product = checks["composition"]["Product"]
                print("Product", product["scope"], product["tokens"], product["availability"])
                for method, condition in product["bounds"].items():
                    print(method, condition)
            if checks["format"] >= 15:
                roles = checks["composition"]["FixedRoles"]
                print("Portfolio", roles["observations"], roles["roles"], roles["availability"])
                print("Assumptions", *roles["assumptions"], sep="\n  ")
            if checks["format"] >= 16:
                name = release.Market(checks["format"]).name
                market = checks["composition"][name]
                print(name, market["history"], market["roles"], market["availability"])
                if checks["format"] >= 17:
                    print(name, market["dialogue"])
                    for rule in market["products"]:
                        print(f'{name} {rule["property"]} {rule["method"]} '
                              f'{rule["input"]} to {rule["output"]} at {rule["fee"]}/{rule["scale"]}')
                for rule in market.get("distinct", []):
                    print(name, rule["property"], rule["left"], rule["right"])
                if checks["format"] >= 19:
                    print(name, "successful swaps imply", market["senderOnSuccess"])
                if checks["format"] >= 20:
                    print(name, market["frameGas"], market["funding"])
                print("Assumptions", *market["assumptions"], sep="\n  ")
            for name in release.liquidity_pools(checks["format"]):
                pool = checks["composition"][name]
                print(name, pool["roles"], pool["frameGas"], pool["funding"])
                print(name, pool["facts"], pool["availability"])
                print(name, "successful swaps imply", pool["senderOnSuccess"])
                if "seed" in pool:
                    print(name, pool["seed"])
                for rule in pool["products"] + pool["liquidity"]:
                    print(name, rule)
                print("Assumptions", *pool["assumptions"], sep="\n  ")
            if checks["format"] >= 11:
                for label, record in (("Collection", token), ("Product", product)):
                    coverage = record["boundTokenEffects"]
                    print(label, coverage["property"], ", ".join(coverage["methods"]))
                    if checks["format"] >= 12:
                        print(label, coverage["readProperty"])
                    if checks["format"] >= 14:
                        print(label, coverage["frameGas"], coverage["funding"])
                    print(coverage["guarantee"], coverage["requires"], coverage["views"], sep="\n  ")
    print(f"Verified {revision} including Lean replay, bytecode and ABI"
          + (f", solver controls, {description}" if trusted else "") + ("" if compiler_only else ", benchmark tables"))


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

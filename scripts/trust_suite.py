"""Rebuild scalar and linked bytecode packages with explicit trust settings and independent controls."""
import argparse
from collections import Counter
from importlib.metadata import version
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from release import (ROLES_SOURCE, ROLES_CLIENT, ROLES_PROOF, fixed_roles_record,
                     MARKET, MARKET_PRODUCTS, Market, measured_market_record, liquidity_pools,
                     PRODUCT_SOURCE, PRODUCT_RULES, product_record,
                     FIXED_ASSUMED, FIXED_LINK, ROOT, TOKEN_CLIENT, TOKEN_IMAGES,
                     TOKEN_LINK, TOKEN_SOURCE, TRUSTED_FORMAT, dump,
                     fixed_assumed_record, fixed_link_record, fixed_token_record, sha)
from verify_inventory import obj
from property_proof import prove
from trust_composition import histories, replacements
from trust_peer import certified


def run(action, source, bundle, policy, reject=None, *, engine="auto"):
    cmd = [sys.executable, "-B", "scripts/hence_alpha.py", action, source, bundle, "--engine", engine]
    if policy:
        cmd += ["--trust", policy]
    print(action, source.name, policy or "kernel", "negative control" if reject else "", flush=True)
    if not reject:
        subprocess.run(cmd, cwd=ROOT, check=True)
        return
    result = subprocess.run(cmd, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if result.returncode <= 0 or reject not in result.stdout:
        raise ValueError(f"expected rejection {reject!r}\n{result.stdout}")


def packages(root):
    for example, policies in (("Claim", (None, "native")), ("Matching", ("z3", "cvc5"))):
        source = ROOT / "examples/auto" / (example + ".hence")
        base, inputs = None, None
        for policy in policies:
            name = example + "-" + (policy or "kernel")
            bundle = root / name
            for action in ("build", "verify"):
                run(action, source, bundle, policy)
            outputs = {f: sha((bundle / f).read_bytes()) for f in
                       ("source.hence", "abi.json", "plan.json", "runtime.hex", "creation.hex")}
            if base is not None and base != outputs:
                raise ValueError(f"proof policy changed program {example}")
            base = outputs
            receipt = {"policy": policy or "kernel", "program": outputs,
                       "manifest": sha((bundle / "manifest.json").read_bytes())}
            if policy:
                report = json.loads((bundle / "trust.json").read_bytes())
                facts = report["additional"]
                counts = Counter(row["provider"] for row in facts)
                expected = {"native_decide"} if policy == "native" else {"native_decide", policy}
                if report["policy"] != policy or set(counts) != expected:
                    raise ValueError(f"unexpected trust dependencies {counts}")
                receipt.update(report=name + "/trust.json", facts=dict(counts))
                if policy != "native":
                    queries = sorted(row["query"] for row in facts if row["provider"] == policy)
                    if not any(re.search(r"\(assert \(not \(<= \(\* v\d+ v\d+\) 2500\)\)\)$", q)
                               for q in queries):
                        raise ValueError("missing nonlinear invariant in final proof")
                    if inputs is not None and inputs != queries:
                        raise ValueError("solvers did not check the same obligations")
                    inputs = queries
            yield name, receipt


def fixed_packages(root):
    """Pin the deployment, ABI, history theorem and actual SMT inputs."""
    from trust_pipeline import fixed_packages as build
    examples = (("Settings", ("native",)), ("Bounds", ("z3", "cvc5")),
                ("Count", ("native",)), ("CountCache", ("native",)), ("Collection", ("native",)),
                ("Portfolio", ("native",)), (MARKET.name, ("native",)))
    # Link replays these packages from source. Keep standalone rechecks for the rest.
    linked = {*FIXED_LINK, TOKEN_CLIENT, ROLES_CLIENT, MARKET.client}
    build((ROOT / "examples/fixed" / (name + ".lean"), root / label, policy, label not in linked)
          for name, policies in examples for policy in policies for label in [name + "-" + policy])
    for name, policies in examples:
        source = ROOT / "examples/fixed" / (name + ".lean")
        first = None
        for policy in policies:
            label = name + "-" + policy
            bundle = root / label
            report = json.loads((bundle / "trust.json").read_bytes())
            facts = report["additional"]
            counts = Counter(fact["provider"] for fact in facts)
            expected = {"native_decide"} if policy == "native" else {"native_decide", policy}
            if report["policy"] != policy or set(counts) != expected:
                raise ValueError(f"unexpected Fixed trust dependencies {counts}")
            queries = sorted(fact["query"] for fact in facts if fact["provider"] == policy)
            if policy != "native":
                stages = {stage for stage in ("deployed", "preserved")
                          if any(f".{stage}." in fact["name"] and fact["provider"] == policy
                                 and "(assert (not (<= (*" in fact["query"] for fact in facts)}
                if len(stages) != 2:
                    raise ValueError("incomplete nonlinear Fixed constructor or action invariant")
            hashes = {p.name: sha(p.read_bytes()) for p in bundle.iterdir()}
            program = {f: hashes[f] for f in ("abi.json", "creation.hex", "runtime.hex")}
            if first is not None and first != (program, queries):
                raise ValueError(f"Fixed solver inputs or code differ for {name}")
            first = program, queries
            yield label, dict(source=source.relative_to(ROOT).as_posix(), policy=policy,
                              files=hashes, facts=dict(counts), theorem=report["theorem"])


def fixed_link(root):
    cmd = [sys.executable, "-B", "scripts/hence_alpha.py", "link"]
    for label in FIXED_LINK:
        name, _ = label.split("-")
        cmd.extend([f"examples/fixed/{name}.lean", root / label])
    cmd.extend(["--trust", "native", "--out", root / "FixedLink/FixedLink.lean"])
    subprocess.run(cmd, cwd=ROOT, check=True)
    return fixed_link_record(root)


def link_roles(root, source, client, proof, peers, tokens, *, products=(), distinct=(), funded=False):
    cmd = [sys.executable, "-B", "scripts/hence_alpha.py", "link-roles", source, root / client]
    for field, label in peers.items():
        cmd.extend(["--peer", field, "examples/fixed/" + label.split("-")[0] + ".lean", root / label])
    for field in tokens:
        cmd.extend(["--token", field])
    for rule in products:
        cmd.extend(["--product", *rule])
    for pair in distinct:
        cmd.extend(["--distinct", *pair])
    if funded:
        cmd.append("--funded")
    subprocess.run([*cmd, "--trust", "native", "--out", root / proof], cwd=ROOT, check=True)
    # Check the exact joined statement against the independently emitted packages.
    # This runs in the selected source tree, never by importing the supplied bundle.
    from fixed_roles import assemble, literal
    items = []
    for label in (client, *peers.values()):
        name = label.split("-")[0]
        items.append(((ROOT / "examples/fixed" / (name + ".lean")).read_text(), name,
                      {p.name: p.read_text() for p in (root / label).iterdir()}))
    images = tuple(literal(ROOT / p) for p in TOKEN_IMAGES)
    table = None
    if funded:
        from fixed_funding import proposal
        (item,) = items
        table = proposal(*item)
    _, statement, evidence, binding, _ = assemble(
        items, [*peers, *tokens], images, "native", products=products, distinct=distinct, table=table)
    if (root / proof).read_bytes() != (statement + evidence + binding).encode():
        raise ValueError(f"{client} role delivery differs from its input packages")


def mixed_roles(root):
    link_roles(root, ROLES_SOURCE, ROLES_CLIENT, ROLES_PROOF, {"counter": FIXED_LINK[1]}, ["token"])
    return fixed_roles_record(root, ROOT)


def measured_market(root, version=TRUSTED_FORMAT):
    cfg = Market(version)
    link_roles(root, cfg.source, cfg.client, cfg.proof, {}, ["coinX", "coinY"],
               products=MARKET_PRODUCTS, distinct=cfg.distinct, funded=cfg.funded)
    return measured_market_record(root, ROOT, version)


def fixed_assumed(root):
    # Treat the reply bound as a separate law, never as a result of FixedLink.
    subprocess.run([sys.executable, "-B", "scripts/hence_alpha.py", "prove", "examples/fixed/CountCache.lean",
                    "--engine", "fixed", "--bound", "saved <= 100", "--assume", "count() <= 100",
                    "--package", root / FIXED_LINK[0], "--trust", "native",
                    "--out", root / FIXED_ASSUMED], cwd=ROOT, check=True)
    return fixed_assumed_record(root)


def fixed_token(root):
    subprocess.run([sys.executable, "-B", "scripts/hence_alpha.py", "link-token", TOKEN_SOURCE, root / TOKEN_CLIENT,
                    "--creation", TOKEN_IMAGES[0], "--runtime", TOKEN_IMAGES[1],
                    "--trust", "native", *(["--funded"] if TRUSTED_FORMAT >= 14 else []), "--out", root / TOKEN_LINK], cwd=ROOT, check=True)
    return fixed_token_record(root, ROOT, TRUSTED_FORMAT)


def product(root):
    cmd = [sys.executable, "-B", "scripts/hence_alpha.py", "certify", PRODUCT_SOURCE, root / "Product",
           "--engine", "fixed", "--trust", "z3", "--rules", ROOT / PRODUCT_RULES,
           "--link-token", *(["--funded"] if TRUSTED_FORMAT >= 14 else []), "--expected-calls", "100"]
    subprocess.run(cmd, cwd=ROOT, check=True)
    return product_record(root, ROOT, TRUSTED_FORMAT)


def liquidity_market(root, name):
    import liquidity_bundle
    subprocess.run([sys.executable, "-B", "scripts/hence_alpha.py", "certify",
                    f"examples/fixed/{name}.lean", root / name,
                    "--engine", "fixed", "--trust", "native", "--rules",
                    f"examples/fixed/{name}.rules", "--expected-calls", "100"],
                   cwd=ROOT, check=True)
    subprocess.run([sys.executable, "-B", "scripts/test_liquidity_bundle.py", root / name], cwd=ROOT, check=True)
    return liquidity_bundle.record(root, ROOT, name)


def composition(root):
    source = ROOT / "examples/auto/curves/TwoWay.hence"
    bundle = root / "TwoWay-kernel"
    run("build", source, bundle, None)
    # prove replays the package under the default policy, then binds its
    # deployed bytes to every finite history of the source measure.
    model = root / "TwoWay.lean"
    prove(source.read_bytes(), b"x * y", model, bundle)
    cases = {"TwoWay": dict(policy="kernel", query="x * y", order="nondecreasing",
                            package=bundle.name, model=model.name)}
    for name, check, solver in [("Peak", histories, "cvc5"), ("Migration", replacements, "z3"),
                                ("CertifiedPeer", certified, "z3")]:
        folder = root / name
        folder.mkdir()
        cases[name] = check(folder, solver)
    for name, case in cases.items():
        folder = root if name == "TwoWay" else root / name
        files = [folder / model.name, *bundle.rglob("*")] if folder == root else folder.rglob("*")
        case["files"] = {p.relative_to(root).as_posix(): sha(p.read_bytes()) for p in files if p.is_file()}
    cases["FixedLink"] = fixed_link(root)
    cases["FixedAssumed"] = fixed_assumed(root)
    cases["TokenLink"] = fixed_token(root)
    cases["Product"] = product(root)
    cases["FixedRoles"] = mixed_roles(root)
    cases[MARKET.name] = measured_market(root)
    for name in liquidity_pools(TRUSTED_FORMAT):
        cases[name] = liquidity_market(root, name)
    return cases


def fixed_controls(tmp):
    for name, before, after in (("WrongInit", "low := 1", "low := 2"),
                                ("WrongSet", "lo ≤ hi", "hi ≤ lo")):
        code = (ROOT / "examples/fixed/Bounds.lean").read_text()
        if code.count(before) != 1:
            raise ValueError(f"missing mutation point for {name}")
        source = tmp / (name + ".lean")
        source.write_text(code.replace("Bounds", name).replace(before, after))
        for solver in ("z3", "cvc5"):
            bundle = tmp / (name + "-" + solver)
            run("build", source, bundle, solver, f"{solver} did not establish unsat (exit 0): sat",
                engine="fixed")
            if bundle.exists():
                raise ValueError(f"published invalid {name} package")


def controls(root, tmp):
    subprocess.run([sys.executable, "-B", "scripts/test_checked_relation.py", "--solvers"], cwd=ROOT, check=True)
    source = ROOT / "examples/auto/Matching.hence"
    failed = tmp / source.name
    failed.write_bytes(source.read_bytes().replace(b"2500", b"2499"))
    for solver in ("z3", "cvc5"):
        run("build", failed, tmp / solver, solver, f"{solver} did not establish unsat (exit 0): sat")
    fixed_controls(tmp)
    candidate = tmp / "altered"
    shutil.copytree(root / "Matching-z3", candidate)
    run("verify", source, candidate, None, "unexpected package contents")
    # Recompute the outer manifest so only fresh proof replay can detect the change.
    path = candidate / "trust.json"
    report = json.loads(path.read_bytes())
    report["additional"].pop()
    path.write_bytes(obj(report))
    manifest = candidate / "manifest.json"
    manifest.write_bytes(obj({**json.loads(manifest.read_bytes()), "trust.json": sha(path.read_bytes())}))
    run("verify", source, candidate, "z3", "trust report or manifest differs from fresh replay")


def suite(target):
    versions = {}
    for pin in (ROOT / "requirements-solvers.txt").read_text().splitlines():
        name, expected = pin.split("==")
        versions[name] = version(name)
        if versions[name] != expected:
            raise ValueError(f"install requirements-solvers.txt, expected {pin}")
    target.parent.mkdir(parents=True, exist_ok=True)
    if target.exists():
        raise ValueError(f"expected fresh output directory {target}")
    with TemporaryDirectory(dir=target.parent) as folder:
        tmp = Path(folder)
        root = tmp / "Trusted"
        root.mkdir()
        receipts = dict(packages(root))
        controls(root, tmp)
        fixed = dict(fixed_packages(root))
        dump(root / "manifest.json", dict(
            format=TRUSTED_FORMAT, packages=receipts, fixed=fixed,
            composition=composition(root), versions=versions,
            toolchain=(ROOT / "lean-toolchain").read_text().strip(),
            rejected=["Matching-2499-z3-sat", "Matching-2499-cvc5-sat", "implicit-trust", "altered-report",
                      "Peak-decrease-cvc5-sat", "Migration-2499-z3-sat", "CertifiedPeer-omitted-z3-fact",
                      "WrongInit-z3-sat", "WrongInit-cvc5-sat", "WrongSet-z3-sat", "WrongSet-cvc5-sat"]))
        root.rename(target)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    suite(parser.parse_args().output.absolute())

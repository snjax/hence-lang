"""Check the linked SharePool profile as data before the independent Git rebuild."""
import json
import re

import fixed_certify
import fixed_pair_roles
import fixed_pair_scope
import fixed_rules
import fixed_token_link
import release


# These requirements belong to the release profile. A change to the example
# rules must not silently reduce the obligations of an existing profile.
ASSETS = ("coinX", "coinY")
PRODUCTS = (("sellX", *ASSETS, "997", "1000"), ("sellY", *reversed(ASSETS), "997", "1000"))
LIQUIDITY = tuple((side, method, *ASSETS, "shares[msg.sender]", "supply") for side, method in
                  (("seed", "seed"), ("add", "addLiquidity"), ("remove", "removeLiquidity")))
EXPECTED = fixed_rules.Rules(None, None, (), (), tokens=ASSETS, distinct=(ASSETS,),
                             products=PRODUCTS, liquidity=LIQUIDITY)


def dependencies(report, proof, base):
    names = release.token_dependencies(report, release.sha(proof))
    audit = json.loads(report.read_bytes())
    tags = ["catalog", "covered", "effects0", "effects1", "scanned"]
    extra = audit["additional"][len(base):]
    if (set(audit) != {"policy", "theorem", "standard", "additional", "sourceProofSHA256"}
            or audit["additional"][:len(base)] != base or len(extra) != len(tags)
            or any(set(row) != {"name", "claim", "provider"} or not isinstance(row["claim"], str)
                   or not re.fullmatch(r"FormalEVM\.RoleLink\." + tag + r"\._native\.native_decide\.ax_\d+_\d+",
                                       row["name"]) for row, tag in zip(extra, tags))):
        raise ValueError("Unexpected SharePool token dependencies")
    return {"native_decide": len(names)}


def record(folder, source, *, version=release.SHARE_POOL_FORMAT):
    """Regenerate the complete economic specification from approved inputs.

    No Lean or Python from the supplied artifact runs here. verify_release
    separately rebuilds the proofs and native reports from the pinned commit.
    """
    if type(version) is not int or version not in (2, 3):
        raise ValueError("Unsupported linked SharePool format")
    callbacks = version == 3
    package = folder / "package"
    proof, report = folder / "RoleLink.lean", folder / "RoleLink.lean.trust.json"
    if (folder.is_symlink() or not folder.is_dir() or set(folder.iterdir()) != {package, proof, report}
            or any(p.is_symlink() or not p.is_file() for p in (proof, report))):
        raise ValueError("Unexpected linked SharePool layout")
    client = release.share_pool_record(package, source, callbacks=callbacks)
    rules, scope = source / release.SHARE_POOL_RULES, source / release.SHARE_POOL_REQUESTS
    images = [source / name for name in release.TOKEN_IMAGES]
    if any(p.is_symlink() or not p.is_file() for p in (rules, scope, *images)):
        raise ValueError("Missing linked SharePool inputs")
    requests = fixed_pair_scope.read(scope)
    if fixed_rules.read(rules) != EXPECTED or len(requests) != 57:
        raise ValueError("Unexpected SharePool rules or request scope")
    files = {p.name: p.read_text() for p in package.iterdir()}
    parts = fixed_pair_roles.obligation(
        "SharePool", files, "native", ASSETS, [fixed_token_link.literal(p) for p in images],
        False, requests=requests, distinct=EXPECTED.distinct, products=PRODUCTS, liquidity=LIQUIDITY,
        callbacks=callbacks)
    _, text = fixed_certify.extension("RoleLink", *parts, files, "native", "RoleLink")
    if callbacks and "Batch.PairHistory.RoleCallbacks " not in text:
        raise ValueError("Missing SharePool role callback guarantee")
    if proof.read_bytes() != text.encode():
        raise ValueError("Mismatched SharePool role proof, scope or economic rules")
    facts = dependencies(report, text.encode(), json.loads(files["trust.json"])["additional"])
    return dict(
        format=version, profile="certified-tokens", history="PairHistory.DialogueSeries",
        **({"callbacks": "PairHistory.RoleCallbacks"} if callbacks else {}),
        files=release.inventory(folder), facts=facts, client=client,
        source=client["source"], sourceSHA256=client["sourceSHA256"],
        rules=release.SHARE_POOL_RULES, rulesSHA256=release.sha(rules.read_bytes()),
        requests=release.SHARE_POOL_REQUESTS, requestsSHA256=release.sha(scope.read_bytes()),
        requestCount=len(requests), tokenImages={p.name: release.sha(p.read_bytes()) for p in images},
        tokens=list(ASSETS), distinct=[list(ASSETS)], products=list(map(list, PRODUCTS)),
        liquidity=list(map(list, LIQUIDITY)),
        requires=["PairHistory.Covers", "Remote.pins", "initial token representation", "separated token keys"],
        assumptions=[
            "Successful creation outside precompiles and finite direct calls.",
            "Allowance accesses must stay within the pairs inferred from the supplied requests.",
            "Both token addresses must have the certified ERC20 runtime installed.",
            "Balance claims require initially represented token states and separated token keys.",
            "Liquidity rounding uses balance replies. Calls can revert. No gas sufficiency claim.",
        ])

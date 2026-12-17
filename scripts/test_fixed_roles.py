"""Check the complete Portfolio link and negative controls with regenerated statements."""
import argparse
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import fixed_roles as roles
import fixed_views as views
from test_market import rejected

BASE = views.fixed.ROOT / "examples/fixed"


def controls(package, provider, proof):
    items = []
    for name, directory in (("Portfolio", package), ("Count", provider)):
        files = {p.name: p.read_text() for p in directory.iterdir()}
        items.append(((BASE / f"{name}.lean").read_text(), name, files))
    statement = proof.read_text().split("def Delivery : Prop :=")[-1].split("#eval", 1)[0]
    definitions = proof.read_text().split("def Delivery : Prop :=")[0]
    assert statement.count("Timed.FixedNetwork.Deployments") == len(items)
    for goal in ("Timed.Calls.GetterAnswers s.counter role0", "Timed.Calls.TokenAnswers s.token role1",
                 "Batch.Local.getterLaw image0", "TokenPeer.law tokenBody"):
        assert goal in definitions, goal
    for goal in ("Timed.BoundRoles", "Timed.ThreadedRoles", "Timed.TokenThread", "Timed.TokenHistory", "Remote.Services providerLaw roles images",
                 "Timed.BoundAnswers", "Timed.TokenRoutes tokenABI tokenTargets", "Timed.BoundTokenEffects",
                 "Batch.Local.GetterValues role0", "Remote.Supplies roles images"):
        assert goal in statement, goal
    assert "tokenTargets" in statement.split("Timed.BoundTokenEffects", 1)[1]
    receipt = json.loads(proof.with_name(proof.name + ".trust.json").read_text())
    assert receipt["sourceProofSHA256"] == hashlib.sha256(proof.read_bytes()).hexdigest()
    assert {a["provider"] for a in receipt["additional"]} == {"native_decide"}
    assert any("RoleLink" in a["name"] for a in receipt["additional"])
    token = (roles.literal(roles.DEFAULT / "token.creation.hex"),
             roles.literal(roles.DEFAULT / "token.runtime.hex"))
    for fields in ([], ["token", "token"]):
        rejected(lambda: roles.validate(fields), "unique field")
    for field in ("s.counter", "token ", "bad\nfield"):
        rejected(lambda: roles.validate([field]), "invalid external field")
    # Keep the client bytes unchanged. Even a fresh proposal must fail if it
    # puts the counter on the token address, omits a route or adds a dead role.
    for fields, tok, marker in ((["token", "counter"], token, "ERC20 ABI mismatch at counter"),
                                (["counter"], None, "an external address field is missing"),
                                (["counter", "token", "last"], token, "unused external role")):
        rejected(lambda: roles.replay(items, fields, tok, "native"), marker)
        print("Rejected role selection", fields, flush=True)
    changed = token[1].copy()
    changed[-1] ^= 1
    rejected(lambda: roles.replay(items, ["counter", "token"], (token[0], changed), "native"),
             "Type mismatch")
    print("Rejected a mismatched token runtime. Joint proof and trust ledger checked.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path, nargs="?")
    parser.add_argument("provider", type=Path, nargs="?")
    args = parser.parse_args()
    if bool(args.package) != bool(args.provider):
        parser.error("provide both input packages, or omit both to build fresh ones")
    with TemporaryDirectory() as tmp:
        if not args.package:
            args.package, args.provider = Path(tmp) / "Portfolio", Path(tmp) / "Count"
            views.run("build", BASE / "Portfolio.lean", args.package, "native")
            views.run("build", BASE / "Count.lean", args.provider, "native")
        out = Path(tmp) / "Portfolio.lean"
        roles.link(BASE / "Portfolio.lean", args.package,
                   [("counter", BASE / "Count.lean", args.provider)], ["token"], out, trust="native")
        controls(args.package, args.provider, out)


if __name__ == "__main__":
    main()

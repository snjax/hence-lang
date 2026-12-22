"""Check the final Lean statement and the independently executed ABI exporter."""
import json
from pathlib import Path

TRUSTED = Path(__file__).resolve().parents[1] / "trusted"
PREFIX = "HENCE_ROOT "
# Each pair is one Lean And, preserving order and nesting in the actual type.
CLAIMS = {
    "Delivery": "Delivery",
    "Required": "Required",
    "WithReceipts": "WithReceipts",
    "LocalBook": ("Delivery", "LocalDelivery"),
    "StoredBook": ("Delivery", ("SupplyDelivery", "StoredSupply")),
    "StoredLocalBook": (("Delivery", "LocalDelivery"), ("SupplyDelivery", "StoredSupply")),
    "BookHistory": ("Delivery", ("SupplyDelivery", ("StoredSupply", "RequestedHistory"))),
    "LocalBookHistory": (("Delivery", "LocalDelivery"), ("SupplyDelivery", ("StoredSupply", "RequestedHistory"))),
}


def policies():
    """An include names a previously declared set. Each profile is closed."""
    groups, roots = {}, {}
    current = None
    for raw in (TRUSTED / "delivery-roots.txt").read_text().splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        if line.startswith("[") and line.endswith("]"):
            key, *args = line[1:-1].split()
            if key in groups:
                raise ValueError(f"Duplicate statement inventory {key}")
            if args:
                target, abi = args
                if target not in CLAIMS or abi not in groups:
                    raise ValueError(f"Invalid statement inventory {key}")
                roots[key] = target, abi
            current = groups[key] = set()
        elif current is not None and line.startswith("+"):
            current.update(groups[line[1:]])
        elif current is not None and line.startswith("Hence."):
            current.add(line)
        else:
            raise ValueError(f"Invalid inventory line {line!r}")
    return groups, roots


def policy(profile):
    groups, roots = policies()
    if profile == "issuance":
        return {"Hence.SourceClaim.Issuance": groups["issuance"]}
    key, override = profile if isinstance(profile, tuple) else (profile, None)
    if key not in roots:
        raise ValueError(f"Missing statement inventory {key}")
    target, abi = roots[key]
    if override is not None:
        if not key.startswith("upgrade-") or override not in ("abi-auto", "abi-factory", "abi-readers"):
            raise ValueError("Invalid upgrade ABI inventory")
        abi = override
    return {"Hence.Request." + target: groups[key], "Hence.Request.exportABI": groups[abi]}


def claim_expr(claim):
    if isinstance(claim, str):
        return f"(mkConst `Hence.Request.{claim})"
    left, right = claim
    return f"(mkApp2 (mkConst `And) {claim_expr(left)} {claim_expr(right)})"


def prepare(expected, profile):
    # Preserve the package and standalone proof text for existing source books.
    # Only the regenerated verifier input is transformed. Name the very action
    # executed by #eval so the inventory cannot point at a different exporter.
    if not isinstance(profile, str) or not profile.startswith("book"):
        return expected
    prefix = '#eval IO.println ("ABI " ++ '
    if expected.count(prefix) != 1:
        raise ValueError("Expected exactly one book ABI exporter")
    before, after = expected.split(prefix)
    expr, rest = after.split("\n", 1)
    return (before + 'def exportABI : IO Unit := IO.println ("ABI " ++ ' + expr +
            "\n#eval exportABI\n" + rest)


def instrument(binding, profile):
    if profile == "issuance":
        subject = """  let root := `Hence.SourceClaim.issuedSupply
  let target := `Hence.SourceClaim.Issuance
  let claim := mkConst target
  let source := env.mainModule
  let exports : List Name := []"""
    else:
        target = next(iter(policy(profile))).split(".")[-1]
        subject = f"""  let root := `Hence.Request.delivered
  let target := `Hence.Request.{target}
  let claim := {claim_expr(CLAIMS[target])}
  let source := `Expected
  let exports := [`Hence.Request.exportABI]"""
    probe = (TRUSTED / "DeliveryClosure.lean.in").read_text()
    return ("import Lean.Meta.Basic\nimport Lean.Util.FoldConsts\n" + binding + "\n" +
            probe.replace("@SUBJECT@", subject))


def validate(report, profile):
    pending = policy(profile)
    for line in report.splitlines():
        if not line.startswith(PREFIX):
            continue
        row = json.loads(line[len(PREFIX):])
        if not isinstance(row, list) or len(row) != 2:
            raise ValueError("Malformed statement inventory")
        name, modules = row
        if not isinstance(name, str) or name not in pending:
            raise ValueError(f"Unexpected or repeated statement inventory {name!r}")
        if (not isinstance(modules, list) or not all(isinstance(x, str) for x in modules)
                or len(set(modules)) != len(modules)):
            raise ValueError(f"Malformed statement modules for {name}")
        expected = pending.pop(name)
        found = set(modules)
        if found != expected:
            raise ValueError(f"Statement inventory mismatch for {profile} {name}, "
                             f"added {sorted(found - expected)}, missing {sorted(expected - found)}")
    if pending:
        raise ValueError(f"Missing statement inventories {sorted(pending)}")

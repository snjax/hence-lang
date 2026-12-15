"""Reconstruct a ledger package from the user's bytes and audit it without the emitter."""
import argparse
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from package_replay import replay
from verify_fixed import ROOT, run, unique
from verify_inventory import WORK, literal, name, nat, obj, pairs, seq

ROOTS = ("LedgerBundle.delivered", "LedgerBundle.observed")
FILES = ("source.fem", "abi.json", "plan.json", "runtime.hex", "creation.hex", "LedgerBundle.lean")


def parse(raw):
    """Lean only reads the .fem as a binary file. Source text is never a Lean command."""
    if not 0 < len(raw) <= 16384:
        raise ValueError("expected 1..16384 bytes of ledger source")
    WORK.mkdir(exist_ok=True)
    run(ROOT, "build", "FormalEVM.Proof.Ledger.Json")
    with TemporaryDirectory(dir=WORK) as tmp:
        path = Path(tmp) / "source.fem"
        path.write_bytes(raw)
        data = json.loads(run(ROOT, "env", "lean", "--run", "scripts/Ledger.lean", str(path)))
    if "error" in data:
        raise ValueError(data["error"])
    return data


def flag(x):
    if type(x) is not bool:
        raise ValueError("expected a boolean")
    return "true" if x else "false"


def term(expr):
    match expr:
        case ["lit", n]:
            return f"(.lit {nat(n)})"
        case ["shares"]:
            return ".shares"
        case ["units", second]:
            return f"(.units {flag(second)})"
        case [op, left, right] if op in {"add", "mul", "sub", "div"}:
            return f"(.combine .{op} {term(left)} {term(right)})"
        case _:
            raise ValueError("unsupported ledger expression")


def portion(expr):
    match expr:
        case ["amount"]:
            return ".amount"
        case ["rest", x]:
            return f"(.rest {portion(x)})"
        case ["fraction", x, k, d]:
            scale = "none" if k is None else f"(some {nat(k)})"
            return f"(.fraction {portion(x)} {scale} {nat(d)})"
        case _:
            raise ValueError("unsupported portion expression")


def operand(spec):
    match spec:
        case ["sender"]:
            return ".sender"
        case [tag, n] if tag in {"addr", "lit", "arg"}:
            return f"(.{tag} {nat(n)})"
        case _:
            raise ValueError("unsupported ledger operand")


def condition(spec):
    match spec:
        case [cmp, x, y] if cmp in {"eq", "ne", "le", "lt"}:
            return f"⟨.{cmp}, {operand(x)}, {operand(y)}⟩"
        case _:
            raise ValueError("unsupported ledger condition")


def entry(m):
    op = m["op"]
    if op == "word":
        op = "word " + nat(m["literal"])
    elif op == "split":
        op = f"split {portion(m['expr'])}"
    elif op == "formula":
        op = f"formula {flag(m['pair'])} {term(m['expr'])}"
    elif op not in {"total", "balance", "allowance", "send", "spend", "approve"}:
        raise ValueError("unsupported ledger operation")
    conditions = seq(map(condition, m.get("conditions", [])))
    return f"⟨{name(m['name'])}, .{op}, {conditions}⟩"


def definitions(raw, plan, init, rt, *, quote_creation=False):
    """Only validated identifiers and unsigned literals may cross the code boundary."""
    # Some DSL imports reserve the token creation. Preserve standalone proof bytes.
    boot = "«creation»" if quote_creation else "creation"
    amount = "none" if plan["grant"] is None else "some " + nat(plan["grant"])
    positions = pairs((m["name"], plan["offsets"][m["name"]]) for m in plan["methods"])
    return f"""def sourceBytes : List Nat := {list(raw)}
def scheme : Scheme :=
  ⟨{name(plan["name"])}, {amount},
   {seq(map(entry, plan["methods"]))},
   {seq(map(name, plan["bytes32Outputs"]))}⟩
def {boot} : Bytes := {list(init)}
def runtime : Bytes := {list(rt)}
def table : IR.Ledger.Table := ⟨{positions}, {nat(plan["fail"])}⟩
def client := runtime.drop {nat(plan["start"])}"""


def certificate(raw, plan, init, rt):
    return f"""import FormalEVM.Proof.Ledger.History
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

namespace LedgerBundle
open FormalEVM EVM DSL.Ledger Proof.Ledger

{definitions(raw, plan, init, rt)}

theorem delivered : Package sourceBytes scheme creation runtime :=
  certify table client (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem observed : Observed sourceBytes scheme creation runtime := delivered.observed

#print axioms delivered
#print axioms observed
end LedgerBundle
"""


def checked_plan(package, parsed):
    raw = (package / "plan.json").read_bytes()
    plan = json.loads(raw, object_pairs_hook=unique)
    if (not isinstance(plan, dict) or set(plan) != set(parsed) | {"start", "offsets", "fail"}
            or raw != obj(plan) or obj(parsed) != obj({k: plan[k] for k in parsed})):
        raise ValueError("plan differs from input or has unexpected fields")
    if (package / "abi.json").read_bytes() != obj(parsed["abi"]):
        raise ValueError("ABI differs from input")
    if (not isinstance(plan["offsets"], dict)
            or set(plan["offsets"]) != {m["name"] for m in parsed["methods"]}):
        raise ValueError("expected one offset per method")
    for pc in [plan["start"], plan["fail"], *plan["offsets"].values()]:
        if type(pc) is not int or not 0 <= pc < 24576:
            raise ValueError("invalid code position")
    return plan


def audit(package, raw, parsed, *, create=False):
    if not create and (package.is_symlink() or {f.name for f in package.iterdir()}
                       != {*FILES, "manifest.json"} or
                       any(f.is_symlink() or not f.is_file() for f in package.iterdir())):
        raise ValueError("unexpected package contents")
    if (package / "source.fem").read_bytes() != raw:
        raise ValueError("source mismatch")
    plan = checked_plan(package, parsed)
    rt = literal(package, "runtime.hex", 24576)
    init = literal(package, "creation.hex", 49152)
    required = certificate(raw, plan, init, rt).encode()
    proof = package / "LedgerBundle.lean"
    if create:
        proof.write_bytes(required)
    elif proof.read_bytes() != required:
        raise ValueError("proof differs from required statement")
    manifest = obj({f: hashlib.sha256((package / f).read_bytes()).hexdigest() for f in FILES})
    if not create and (package / "manifest.json").read_bytes() != manifest:
        raise ValueError("stale ledger manifest")
    print(f"Checking {plan['name']}, {len(init)} creation and {len(rt)} runtime bytes", flush=True)
    replay(required, "LedgerBundle", ROOTS)
    if create:
        (package / "manifest.json").write_bytes(manifest)
    print(f"Verified {plan['name']} manifest {hashlib.sha256(manifest).hexdigest()}", flush=True)
    return raw, plan, init, rt


def verify(source: Path, bundle: Path):
    raw = Path(source).read_bytes()
    audit(Path(bundle), raw, parse(raw))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("bundle", type=Path)
    args = parser.parse_args()
    verify(args.source, args.bundle)

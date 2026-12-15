"""Generate a Lean certificate for the Market router and two post-quote LP settlements."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

import lake_build
import segments

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "backend"))
import market

MODULE = "FormalEVM.Market.Liquidity.Replay"
ROUTER = "FormalEVM.IR.Auto.ServiceReplay"
DEFAULT = ROOT / "examples/historical/ExchangeActions.fem"


def bounds(row):
    return "[" + ",".join(
        "⟨" + ",".join(map(json.dumps, (g["slot"] == 2, g["bound"] == "min",
                                        g["strict"], g["argument"]))) + "⟩"
        for g in row["limits"]) + "]"


def fragments(code, labels, row, side):
    """Split at jumps and storage instructions, independently of absolute PCs."""
    start = labels[side + "Priced"]
    add = side == "add"
    end = labels["issued" if add else "refundShares"]
    sites = [i for i in segments.boundaries(code) if start <= i < end]
    # A zero-constraint policy executes just JUMPDEST. Otherwise the first
    # JUMPI consumes the combined failure bit for the entire list.
    checks = row["limits"]
    stop = next(i for i in sites if code[i] == 0x57) + 1 if checks else start + 1
    gas = 1 + (10 + 15 * len(checks) + 3 * sum(g["strict"] for g in checks) if checks else 0)
    plain, indexed = "x y z", "funds key x y z"

    def part(name, a, b, stack=plain):
        return segments.segment(side + name, a, b, stack, ["*"], code=code)

    yield part("Limit", start, stop)
    yield (f"theorem {side}Guard : Guards code {bounds(row)} {start} {stop} reject {gas} := by\n"
           f"  verify_limits {side}Limit\n")
    jump, = [i+1 for i in sites if i >= stop and code[i] == 0x57]
    load, = [i for i in sites if code[i] == 0x54]
    a, b = [i for i in sites if code[i] == 0x55]
    if add:
        yield part("Fits", stop, jump)
        yield part("Supply", jump, a, "total x y z")
        yield part("Owner", a+1, load)
        yield part("Credit", load+1, b, indexed)
        yield part("Collect", b+1, end)
        yield (f"theorem added : Addition code {bounds(row)} {start} {labels['collect']} {end} reject := by\n"
               f"  replay_add addGuard addFits addSupply addOwner addCredit addCollect {a} {load} {b}\n")
    else:
        yield part("Owner", stop, load)
        yield part("Funds", load+1, jump, indexed)
        yield part("Debit", jump, a, indexed)
        yield part("Supply", a+1, b)
        yield part("Refund", b+1, end)
        yield (f"theorem removed : Removal code {bounds(row)} {start} {end} reject := by\n"
               f"  replay_remove removeGuard removeOwner removeFunds removeDebit removeSupply removeRefund {load} {a} {b}\n")


def dispatch(plan, labels):
    rows = market.entries(plan)
    mode = market.bucket.choose([tag for tag, _ in rows.values()], True)
    pick = "." + mode if isinstance(mode, str) else f".divisor {mode}"
    methods = ", ".join(f"⟨{tag}, {labels[name]}⟩" for name, (tag, _) in rows.items())
    # Use the original declaration order independently of the physical table.
    targets = ", ".join(f"({json.dumps(row['name'])}, {labels[row['name']]})"
                        for row in plan["surface"]["abi"])
    return f"""def plan : IR.Bucket.Plan := ⟨{pick}, [{methods}], some {labels['receive']}, .indexed⟩
def targets : IR.Auto.ServiceReplay.Targets := [{targets}]

theorem dispatch : IR.Auto.ServiceReplay.Certificate raw DSL.Exchange.Full.imports code plan targets {labels['receive']} where
  parsed := by native_decide
  checked := by native_decide
  enabled := rfl
"""


def prelude(source, plan, code, labels):
    init = market.lp.creation({"slots": [], "initial": []}, {}, code)
    header = market.lean_module("Candidate", code, init, labels["reject"])
    header = header.replace("backend/candidate.py", "scripts/market_replay.py")
    header = header.replace("import FormalEVM.EVM.Machine", f"import {MODULE}\nimport {ROUTER}")
    header = header.replace("by decide +kernel", "by native_decide")
    header = header.replace("end FormalEVM.Candidate", "")
    spec = f"""open EVM Market.Liquidity.Replay
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000

def raw : List Nat := {json.dumps(source, ensure_ascii=False)}.toUTF8.data.toList.map UInt8.toNat

"""
    return "\n".join([header, spec, dispatch(plan, labels)])


def certificate(source, plan, code, labels):
    add, remove = (plan["liquidity"][key] for key in ("issue", "burn"))
    spec = f"""theorem parsed : Source raw {bounds(add)} {bounds(remove)} = true := by native_decide
"""
    theorem = f"""theorem settlement : Certificate raw code {bounds(add)} {bounds(remove)}
    {labels['addPriced']} {labels['collect']} {labels['issued']} {labels['removePriced']}
    {labels['refundShares']} reject :=
  ⟨parsed, ⟨rfl, rfl, rfl, rfl⟩, added, removed⟩
"""
    return "\n".join([prelude(source, plan, code, labels), spec, *fragments(code, labels, add, "add"),
                      *fragments(code, labels, remove, "remove"), theorem, "end FormalEVM.Candidate\n"])


def check(text):
    with tempfile.TemporaryDirectory() as temporary:
        path = Path(temporary) / "Settlement.lean"
        path.write_text(text)
        lake_build.run(ROOT, "env", "lean", str(path), check=True, text=True, capture_output=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", nargs="?", default=DEFAULT, type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    source = args.source.read_text()
    plan, = market.trade_plans([source])
    code, labels, _ = market.link_runtime(plan)
    lake_build.build(MODULE, ROUTER)
    text = certificate(source, plan, code, labels)
    try:
        check(text)
    except subprocess.CalledProcessError as error:
        raise SystemExit(error.stdout + error.stderr) from error
    if args.output:
        args.output.write_text(text)
    print("Gated service dispatch, LP post-quote limits and storage paths verified (Lean + native_decide)")


if __name__ == "__main__":
    main()

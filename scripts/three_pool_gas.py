"""Export conditional gas bounds and local progress guarantees for ThreePool.

Run python3 scripts/three_pool_gas.py [--runtime PACKAGE/runtime.hex].
The default client is the image imported by Lean. Optional image arguments
are equality checks against that build, never sources of code or prices.
All rows are conditional on the indicated state and DSL hypotheses.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

import lake_build
import verify
from verify_three_pool import READ_DENIAL_EXTRA, peer_image

ROOT = verify.ROOT
COIN = ROOT / "backend/token.runtime.hex"
LP = ROOT / "backend/curve_lp.runtime.hex"
PROOFS = "Hence.ThreePool.ReadGas"
CALLS = "Hence.IR.Auto.Batch.Timed.Calls"
ENTRY_RULE = "ThreePoolGas.entryFee_eq"
LOCAL = {
    "rule": "ThreePoolGas.localProgress",
    "policy": "Hence.IR.Auto.Coverage.eligible",
    "certificate": "Hence.ThreePool.complete",
    "invariant": "Hence.ThreePool.Ready.supplied",
    "conditions": [
        "Direct call with codeAt equal to the frame owner.",
        "ThreePool.Ready: valid storage fits the DSL fields. Coin, owner, future owner and "
        "LP token addresses fit 160 bits.",
        "The DSL program for this input and state finishes locally with a successful result.",
        "local must hold in a writable frame, staticLocal in a read-only frame.",
    ],
    "guarantee": (
        "For each such state and frame, some final state, cost and threshold exist, "
        "with cost at most the threshold. Below it execution is exceptional with rollback "
        "and zero gas left. At or above it execution returns the DSL result words and "
        "leaves entry gas minus cost. Neither number is exported."
    ),
}
# Numerical rows come only from checked tables. The local progress theorem
# alone supplies no price, even if eligibility holds for a view.
PROFILES = {
    "getters": {
        "local": True,
        "pricing": "Maximum over checked trace branches with cold slot reads.",
        "table": "Hence.ThreePool.GetterGas.checked",
        "conditions": [
            "Surface.Represents holds for the getter layout and the owner's storage.",
            "The bound covers successful returns and reverts on out-of-range indices.",
        ],
    },
    "coins": {
        "peer": "coin",
        "pricing": "Calls.queryCost for the resolved token getter, allowing cold storage.",
        "table": PROOFS + ".Coins.checked",
        "effects": PROOFS + ".Coins.effects",
        "rule": CALLS + ".ReadEstimate.runs",
        "conditions": [
            "Eventful.Ready remoteWords storage: pool slots match the DSL state, "
            "coin addresses fit 160 bits and balances fit words.",
            "Calls.Ready: each selected peer has the coin image and reachable token "
            "state with Token.Represents for the required storage keys.",
            "Calls.PredictedReads: the DSL returns or denies after an ordered prefix of the listed reads, "
            "including key coverage and the results from those token states.",
        ],
    },
    "moves": {
        "peer": "coin",
        "variablePaths": True,
        "pricing": "Maximum over live call paths, including optional transfers, "
                   "using MoveTree.readCap and Token.MaxGas.reserve.",
        "table": "Hence.ThreePool.MoveGas.checked",
        "rule": CALLS + ".MoveEstimate.runs",
        "conditions": [
            "Eventful.Ready remoteWords storage holds. The pool owner address is nonzero.",
            "Calls.Ready holds for the initial token books and the required storage keys.",
            "Calls.PredictedMoves holds for the actual DSL path, including enabled transfers, "
            "the return data from each read and the updated token states after each transfer. "
            "The number and order of the calls may vary with the input state.",
        ],
    },
    "shares": {
        "peer": "lp",
        "pricing": "ReadPeer.rate uses the whole CurveLP profile cap even on a cheap getter.",
        "table": PROOFS + ".Shares.checked",
        "rule": CALLS + ".ReadPeer.runs",
        "conditions": [
            "Eventful.Ready virtualWords storage: pool slots match the DSL state, "
            "amplification parameters, times and balances fit words, LP address fits 160 bits.",
            "ReadPeer.Predict: the DSL returns or denies after an ordered prefix of the listed reads with "
            "their specified results from a valid CurveLP state represented at the LP image.",
        ],
    },
}
PROFILES["estimate"] = dict(PROFILES["shares"], table=PROOFS + ".Shares.estimateChecked")
PROFILES["trade"] = dict(
    PROFILES["moves"], table="Hence.ThreePool.MoveGas.tradeChecked",
    conditions=[
        "Eventful.Ready tradeWords storage holds, including amplification and fee bounds. "
        "The pool address is nonzero.",
        *PROFILES["moves"]["conditions"][1:],
    ],
)
PROFILES["single"] = dict(
    PROFILES["shares"], table=PROOFS + ".Shares.oneChecked",
    conditions=[
        "Eventful.Ready singleWords storage: pool slots match the DSL state, "
        "amplification parameters, times, balances and fee fit words, LP address fits 160 bits.",
        *PROFILES["shares"]["conditions"][1:],
    ],
)

QUERY = "Hence.ThreePool.QueryGas"
for group, table, fields in (("amp", "ampChecked", "ampWords"), ("quotes", "quotesChecked", "quoteWords")):
    PROFILES[group] = {
        "local": True,
        "pricing": "Worst-case branch with cold slot reads and checked subroutine limits.",
        "table": f"{QUERY}.{table}",
        "rule": CALLS + ".GetterEstimate.computedRuns",
        "conditions": [
            f"Eventful.Ready {fields} storage holds. The pool's encoded fields match storage "
            "and all inputs of the local calculation fit words.",
            "Covers the DSL outcome, including reverts and failures inside a subroutine.",
        ],
    }

WRITES = "Hence.ThreePool.LocalGas"
for group, table, pre in (
        ("admin", "writesChecked", "Fits storage"),
        ("apply", "applyChecked", "Eventful.Ready queued storage"),
        ("proposal", "proposalChecked", "Eventful.Ready (Words storage) storage"),
        ("freeze", "freezeChecked", "Eventful.Ready ampWords storage"),
        ("schedule", "scheduleChecked", "Eventful.Ready ampWords storage")):
    PROFILES[group] = {
        "local": True,
        "action": True,
        "pricing": "Worst-case local execution with width checks, lock, events and storage effects.",
        "table": f"{WRITES}.{table}",
        "rule": "Hence.IR.Auto.FrameProof.BoundedReceipt.runs",
        "conditions": [
            f"{pre} holds. The encoded state must match the owner's storage.",
            "Remote.Ready holds for a writable frame with Gate.Installed. "
            "WidthGuard.accepted holds for this method's ABI inputs.",
            "Covers the DSL outcome, including reverts.",
        ],
    }

LIQUIDITY = "Hence.ThreePool.LiquidityGas"
for group, table in (("deposit", "depositChecked"), ("remove", "removeChecked"),
                     ("imbalance", "imbalanceChecked"), ("singleWrite", "singleChecked")):
    layout = "removeWords" if group == "remove" else "singleWriteWords"
    PROFILES[group] = {
        "peers": ["coin", "lp"],
        "variablePaths": True,
        "pricing": "Maximum of coin and CurveLP budgets per child, separately for reads and writes.",
        "table": f"{LIQUIDITY}.{table}",
        "rule": CALLS + ".MoveEstimate.mixedRuns",
        "conditions": [
            f"Eventful.Ready {layout} storage holds. The pool address is nonzero.",
            "Mixed.Ready holds for the initial token books and covered keys. The CurveLP "
            "image represents the LP state at a separate non-precompile address distinct "
            "from the pool and all coin peers.",
            "Mixed.Predict holds for the DSL path through a return or denial, with the specified child "
            "results and state transitions for every token and LP call in sequence.",
        ],
    }


def parse(output):
    roots = {p[k] for p in PROFILES.values() for k in ("table", "effects", "rule") if k in p}
    roots.update((ENTRY_RULE, LOCAL["rule"]))
    audits = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", output, re.M)
    if sorted(name for name, _ in audits) != sorted(roots):
        raise ValueError("Missing or ambiguous Lean axiom report")
    used = {a.strip() for _, items in audits for a in items.split(",")}
    if used - verify.ALLOWED:
        raise ValueError(f"Unexpected axioms: {sorted(used - verify.ALLOWED)}")
    lines = re.findall(r"^READ_GAS (.+)$", output, re.M)
    if len(lines) != 1:
        raise ValueError("Missing or ambiguous Lean gas table")
    return json.loads(lines[0], object_pairs_hook=verify.unique), sorted(used)


def evaluate():
    lake_build.build(PROOFS, "Hence.ThreePool.GetterGas", "Hence.ThreePool.MoveGas",
                     LIQUIDITY, QUERY, WRITES, "Hence.ThreePool.Ready",
                     "Hence.IR.Auto.Progress", stdout=sys.stderr)
    run = lake_build.run(ROOT, "env", "lean", "--trust=0", "scripts/ThreePoolGas.lean",
                         capture_output=True, text=True)
    if run.returncode:
        raise ValueError(run.stderr + run.stdout)
    return parse(run.stdout)


def methods(data):
    result = [dict(h, selector=f"0x{h['selector']:08x}", profile=None, status="unknown",
                   frame=None, body=None, reads=None, reason="Outside the checked gas tables")
              for h in data["methods"]]
    for h in result:
        if type(h["entryFee"]) is not int or h["entryFee"] <= 0:
            raise ValueError("Invalid entry fee")
        if (type(h["view"]) is not bool or type(h["local"]) is not bool or type(h["staticLocal"]) is not bool
                or (h["staticLocal"] and not (h["local"] and h["view"]))):
            raise ValueError("Invalid local eligibility")
    for key, profile in PROFILES.items():
        local = profile.get("local", False)
        group = data[key]
        indices, rows = group["indices"], group["rows"]
        if rows is None:
            rows = [None] * len(indices)
        for i, row in zip(indices, rows, strict=True):
            if type(i) is not int or not 0 <= i < len(result):
                raise ValueError("Invalid or duplicate method index")
            h = result[i]
            if (h["profile"] is not None or local != h["local"]
                    or (local and (h["view"] == profile.get("action", False)
                                   or h["staticLocal"] != h["view"]))):
                raise ValueError("Invalid or duplicate method index")
            h["profile"] = key
            if row is None:
                h["reason"] = "No complete estimate for this group"
                continue
            if (row["signature"] != h["signature"]
                    or (not local and not profile.get("variablePaths") and not row.get("reads"))
                    or (local and row.get("reads") is not None)):
                raise ValueError("Estimate does not match the checked method")
            if any(type(row[k]) is not int or row[k] <= 0 for k in ("frame", "body")):
                raise ValueError("Invalid frame or body cost")
            if row["frame"] != h["entryFee"] + row["body"] + (0 if h["view"] else 105):
                raise ValueError("Frame must equal entry, lock acquisition and body cost")
            h.update(status="conditional", body=row["body"], frame=row["frame"], reads=row.get("reads"))
            if not local:
                if profile.get("variablePaths"):
                    h["denialFrame"] = row["frame"]
                else:
                    if type(row.get("denialFrame")) is not int or row["denialFrame"] != row["frame"] + READ_DENIAL_EXTRA:
                        raise ValueError("Invalid client denial budget")
                    h["denialFrame"] = row["denialFrame"]
            del h["reason"]
    for h in result:
        if h["local"] and h["frame"] is None:
            h.update(profile="local", status="existential")
            del h["reason"]
    return result


def report(runtime=None, coin=COIN, lp=LP):
    data, axioms = evaluate()
    images = {}
    for key, path in (("client", runtime), ("coin", coin), ("lp", lp)):
        image = bytes(data[key])
        if path is not None and peer_image(path) != image:
            raise ValueError(f"{key} bytecode differs from the checked Lean image: {path}")
        images[key] = {"bytes": len(image), "sha256": hashlib.sha256(image).hexdigest()}
    return {
        "format": "hence-three-pool-gas-v3",
        "images": images,
        "scope": {
            "entryFee": "Exact cost from PC 0 through the selector and ABI envelope checks "
                        "for a matching, unlocked, allowed call with enough gas for this prefix. "
                        "Excludes the action lock write and method body. Included in frame where "
                        "known. This is not a sufficient budget for the call.",
            "frame": "Sufficient gas at EVM frame entry for a return or a local method denial, "
                     "including dispatch. Excludes transaction intrinsic "
                     "gas, deployment and any parent frame. Actual consumption may be lower.",
            "denialFrame": "For methods with peer calls, sufficient frame gas for a client denial "
                           "with exact revert bytes and rollback. Both bounds require every executed "
                           "child call to succeed in the peer model.",
            "body": "Includes lock release for actions. Already included in frame.",
            "reads": "Ordered getter schedule for fixed peer reads. Null otherwise.",
            "peerGas": "Child budget from the certified peer profile, included in body.",
            "conditional": "Numerical frame bound subject to profile conditions.",
            "existential": "Local progress for each successful DSL execution. No numerical estimate.",
            "local": "Local progress policy for a writable frame.",
            "staticLocal": "Local progress policy for a read-only frame.",
            "unknown": "No sufficiency claim for the whole call. Null is not zero.",
        },
        "basis": {
            "axioms": axioms,
            "entryRule": ENTRY_RULE,
            "evaluation": "Lean #eval of checked gas tables and local policies from local Lake imports. "
                          "Python binds the byte images, formats JSON and computes SHA-256.",
        },
        "conditions": [
            "Client code matches the image, address is not a precompile, selector matches, "
            "CALLVALUE is zero and calldata meets minCalldataBytes.",
            "Transient slot zero at the owner is clear. Actions require a writable frame.",
            "For peer profiles only: Remote.Ready holds, including Gate.Installed for actions. "
            "Current execution depth + 1 is at most 1024. Peers are non-precompiles "
            "distinct from the client owner.",
            "All conditions of the method's profile hold. The exporter does not check live state.",
        ],
        "profiles": {**PROFILES, "local": LOCAL},
        "methods": methods(data),
    }


def publish(result, folder):
    """Write once or compare the complete report with a new Lean evaluation."""
    raw = (json.dumps(result, indent=2, sort_keys=True) + "\n").encode()
    path = folder / "report.json"
    if folder.is_symlink() or path.is_symlink():
        raise ValueError("Unexpected link in ThreePoolGas")
    if folder.exists():
        if (not folder.is_dir() or set(folder.iterdir()) != {path} or not path.is_file()
                or path.stat().st_size != len(raw) or path.read_bytes() != raw):
            raise ValueError("ThreePoolGas report differs from the current Lean evaluation")
    else:
        folder.mkdir()
        with path.open("xb") as f:
            f.write(raw)
    return "Replayed ThreePoolGas. SHA256 " + json.dumps({path.name: hashlib.sha256(raw).hexdigest()})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runtime", type=Path, help="require exact match to client runtime hex")
    parser.add_argument("--coin", type=Path, default=COIN, help="verify these coin runtime bytes")
    parser.add_argument("--lp", type=Path, default=LP, help="verify these LP runtime bytes")
    parser.add_argument("--export", type=Path, help="write or replay report.json in this directory")
    opts = vars(parser.parse_args())
    folder = opts.pop("export")
    try:
        result = report(**opts)
        print(publish(result, folder) if folder is not None else json.dumps(result, indent=2, sort_keys=True))
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()

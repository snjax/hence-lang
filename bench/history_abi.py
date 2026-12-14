"""Check ABI compatibility independently of the historical gas/trace inventory."""
import argparse
import csv
import json
import os
import re
import subprocess
import sys
from dataclasses import dataclass
from functools import cache

from history import ROOT, EXP, UNI, CURVE, OUT, PROFILES, binary, read, sha, table

ERC20 = EXP / "erc20"
PROJECTION = "uniswap_lp"
PAIRS = {"erc20": ("Token",), **PROFILES,
         "uniswap": (*PROFILES["uniswap"], "LP", "ExchangeSpec", "Market"),
         "curve": (*PROFILES["curve"], "ThreePool"),
         "curve_lp": (*PROFILES["curve_lp"], "CurveLP"),
         PROJECTION: ("Token", "LP", "ExchangeSpec", "Market")}
# Analogy only. The historical event labels do not indicate ABI compatibility.
LOGS = {
    "uniswap": {"TokenPurchase": "Swap", "EthPurchase": "Swap",
                "AddLiquidity": "Seed,Liquidity.Provided", "RemoveLiquidity": "Liquidity.Removed"},
    "curve": {"TokenExchange": "Exchange", "AddLiquidity": "Seed"},
}


@cache
def digest(signature):
    # Foundry uses Ethereum Keccak, not hashlib.sha3_256. Never ask an RPC.
    value = subprocess.check_output(["cast", "keccak", "-j", "1", signature], text=True,
                                    env=dict(os.environ, TOKIO_WORKER_THREADS="1")).strip()
    assert re.fullmatch("0x[0-9a-f]{64}", value), (signature, value)
    return value


def typename(arg):
    # Inputs here are emitted by Vyper, solc or DSL.Json. Reject unsupported
    # shapes rather than hashing a tuple as the literal string "tuple".
    ty = arg["type"]
    m = re.fullmatch(r"(?:address|bool|string|bytes([1-9][0-9]*)?|u?int([1-9][0-9]*))(?:\[(?:[1-9][0-9]*)?\])*", ty)
    assert m and (not m[1] or int(m[1]) <= 32), ty
    assert not m[2] or int(m[2]) in range(8, 257, 8), ty
    return ty


@dataclass(frozen=True)
class Entry:
    kind: str
    name: str
    inputs: tuple
    outputs: tuple
    mutability: str
    indexed: str
    anonymous: str

    @property
    def signature(self):
        return self.name + "(" + ",".join(self.inputs) + ")"

    @property
    def wire(self):
        if self.kind in ("function", "error"):
            return digest(self.signature)[:10]
        if self.kind == "event" and self.anonymous == "no":
            return digest(self.signature)
        return "-"

    def diff(self, other):
        cols = ("kind", "name", "inputs", "outputs", "mutability", "indexed", "anonymous", "wire")
        return ",".join(k for k in cols if getattr(self, k) != getattr(other, k))


def entry(row, *, legacy=False):
    kind = row["type"]
    if legacy and kind == "function" and row["name"] == "__default__":
        kind = "fallback"
    assert kind in ("function", "event", "error", "constructor", "fallback", "receive"), kind
    name = row["name"] if kind in ("function", "event", "error") else kind
    assert re.fullmatch(r"[a-zA-Z_$][a-zA-Z_$0-9]*", name), name
    params = row.get("inputs", []) if kind in ("receive", "fallback") else row["inputs"]
    args = tuple(map(typename, params))
    outputs = tuple(map(typename, row["outputs"] if kind == "function" else row.get("outputs", [])))
    assert kind == "function" or not outputs
    assert kind not in ("receive", "fallback") or not args
    mut = mask = anonymous = "-"
    if kind == "event":
        assert type(row["anonymous"]) is bool and all(type(a["indexed"]) is bool for a in params)
        anonymous = "yes" if row["anonymous"] else "no"
        mask = "".join("1" if a["indexed"] else "0" for a in params) or "-"
    elif kind != "error":
        mut = row.get("stateMutability")
        if mut is None:
            assert legacy and type(row["constant"]) is type(row["payable"]) is bool
            mut = "payable" if row["payable"] else "view" if row["constant"] else "nonpayable"
        assert mut in ("payable", "nonpayable", "pure", "view")
        assert row.get("constant", mut in ("view", "pure")) is (mut in ("view", "pure"))
        assert row.get("payable", mut == "payable") is (mut == "payable")
        assert kind == "function" or mut in ("nonpayable", "payable")
        assert kind != "receive" or mut == "payable"
    return Entry(kind, name, args, outputs, mut, mask, anonymous)


def index(rows, *, legacy=False):
    entries = {}
    seen = {}
    for row in rows:
        e = entry(row, legacy=legacy)
        key = e.kind, e.signature
        assert key not in entries, ("duplicate", key)
        # Topics, error selectors and function selectors use separate spaces.
        if e.wire != "-" or e.kind != "event":
            prior = seen.setdefault((e.kind, e.wire), e.signature)
            assert prior == e.signature, ("ambiguous", e.kind, e.wire, prior, e.signature)
        entries[key] = e
    return entries


def check_erc20(abi, replay):
    ref = read(ERC20 / "results.json")["contracts"]["reference"]
    for row in (ERC20 / "vendor.sha256").read_text().splitlines():
        expected, filename = row.split()
        assert sha((ERC20 / filename).read_bytes()) == expected, filename
    for filename, expected in ref["sources"].items():
        assert sha((ERC20 / filename).read_bytes()) == expected, filename
    selectors = {e.signature: e.wire[2:] for e in abi.values() if e.kind == "function"}
    assert selectors == read(EXP / "dispatch/erc20.selectors.json")
    for part in ("runtime", "creation"):
        assert sha(binary(ERC20 / f"reference.{part}.hex")) == ref[part]["sha256"]
    if replay:
        # Run the archived compiler driver in its own process without writing
        # new inputs into the experiment directory.
        subprocess.run([sys.executable, "-B", "-c", """
import build, json
from pathlib import Path
ref = json.loads(Path("results.json").read_bytes())["contracts"]["reference"]
s = ref["settings"]
out = build.compile_token("Reference", build.configuration(), s["optimizer"]["runs"], s["viaIR"])
assert out["settings"] == s and out["sources"] == ref["sources"]
assert out["abi"] == json.loads(Path("abi.json").read_bytes())
assert out["selectors"] == json.loads(Path("../dispatch/erc20.selectors.json").read_bytes())
for key in ("runtime", "creation"):
    assert out[key] == Path("reference." + key + ".hex").read_text().strip()
"""], cwd=ERC20, check=True)


def lean(signatures=()):
    return json.loads(subprocess.check_output(
        ["lake", "env", "lean", "--run", "bench/History.lean", *signatures], cwd=ROOT))


def inputs(replay):
    historical = {
        "erc20": index(read(ERC20 / "abi.json")),
        "uniswap": index(read(UNI / "upstream/uniswap_exchange.json"), legacy=True),
        "curve": index(read(CURVE / "abi.json")),
        "curve_lp": index(read(OUT / "curve_lp.abi.json")),
    }
    check_erc20(historical["erc20"], replay)
    # A separate diagnostic, never part of the Exchange coverage denominator.
    selected = {k for k in historical["erc20"] if k[0] in ("function", "event")}
    historical[PROJECTION] = {k: historical["uniswap"][k] for k in selected}
    current = {p: index(abi) for p, abi in lean()["abi"].items()}
    sigs = sorted({e.signature for abi in [*historical.values(), *current.values()] for e in abi.values()
                   if e.kind in ("event", "function", "error")})
    for sig, h in zip(sigs, lean(sigs)["digests"], strict=True):
        assert digest(sig) == f"0x{h:064x}", ("Lean/Foundry", sig)
    return historical, current


def saved(file):
    with (OUT / file).open() as f:
        return list(csv.DictReader(f, delimiter="\t"))


def check_previous(historical, current):
    """Independently reconcile earlier TSV entries. Keep the old measurement checks in history.py."""
    aliases = {}
    events = saved("events.tsv")
    assert {r["contract"] for r in events} == PROFILES.keys()
    for ref, profiles in PROFILES.items():
        left = set(historical[ref].values())
        by_sig = {(e.kind == "event", e.signature): e for e in left}
        assert len(by_sig) == len(left)
        rows = saved(ref + ".tsv") + [x for x in events if x["contract"] == ref]
        for row in rows:
            sig = row["signature"]
            event = "topic0" in row
            e = by_sig.pop((event, sig))
            if event:
                assert (row["topic0"], row["indexed"]) == (e.wire, e.indexed), sig
                label = LOGS.get(ref, {}).get(e.name, "-")
            else:
                assert (row["selector"], row["outputs"], row["mutability"]) == (
                    e.wire, ",".join(e.outputs) or "-", e.mutability), sig
                label = row["analog"]
            exact = ",".join(p for p in profiles if e in current[p].values()) or "-"
            assert exact == row["exact_abi"], (ref, sig, exact)
            if label != "-":
                aliases[ref, e] = label.split(",")
        assert not by_sig, (ref, by_sig)
    return aliases


def candidates(ref, profile, e, right, terms):
    """Identify aliases for diagnosis only. Never use them to calculate coverage."""
    result = {}
    for other in right.values():
        if e.kind == other.kind and (e.name == other.name or (e.wire != "-" and e.wire == other.wire)):
            result[other.signature] = other
    for term in terms:
        if term.startswith("internal."):
            name = term.split(".")[1]
            src = ROOT / "FormalEVM/DSL/Contracts" / (profile + ".lean")
            assert re.search(r"^\s*transition " + re.escape(name) + r"\(", src.read_text(), re.M), term
            assert all(o.name != name or o.kind != "function" for o in right.values()), term
            result[term] = None
            continue
        if "." in term:
            target, term = term.split(".")
            assert target in PROFILES[ref], target
            if target != profile:
                continue
        kind = "event" if e.kind == "event" else "function"
        options = [o for o in right.values() if o.kind == kind and o.name == term]
        assert len(options) == 1, ("unresolved alias", ref, e.signature, profile, term)
        result[options[0].signature] = options[0]
    return result


def render(historical, current):
    labels = check_previous(historical, current)
    catalog = [("contract", "kind", "signature", "selector_or_topic", "outputs", "mutability", "indexed", "anonymous")]
    for name, abi in {"erc20": historical["erc20"], **current}.items():
        for e in sorted(abi.values(), key=lambda x: (x.kind, x.signature)):
            catalog.append((name, e.kind, e.signature, e.wire, ",".join(e.outputs) or "-",
                            e.mutability, e.indexed, e.anonymous))
    summary = [("reference", "profile", "methods", "selectors", "exact", "events", "topics", "exact_events",
                "errors", "error_selectors", "exact_errors", "fallback", "receive", "constructor")]
    gaps = [("reference", "profile", "kind", "signature", "reference_wire", "candidate", "candidate_wire", "diff")]
    for ref, profiles in PAIRS.items():
        left = set(historical[ref].values())
        for profile in profiles:
            right = current[profile]
            entries = set(right.values())
            totals = []
            for kind in ("function", "event", "error"):
                old = {x for x in left if x.kind == kind}
                wires = {x.wire for x in entries if x.kind == kind} - {"-"}
                totals.extend([len(old), sum(e.wire in wires for e in old), len(old & entries)])
            for kind in ("fallback", "receive", "constructor"):
                a, b = ({e for e in items if e.kind == kind} for items in (left, entries))
                totals.append("exact" if a and a == b else "different" if a and b else
                              "reference" if a else "profile" if b else "-")
            summary.append((ref, profile, *totals))
            for e in sorted(left - entries, key=lambda x: (x.kind, x.signature)):
                terms = labels.get((ref, e), ()) if profile in PROFILES.get(ref, ()) else ()
                options = candidates(ref, profile, e, right, terms)
                for label, o in options.items():
                    gaps.append((ref, profile, e.kind, e.signature, e.wire, label,
                                 o.wire if o else "-", e.diff(o) if o else "internal"))
    return {"abi-summary.tsv": table(summary), "abi-current.tsv": table(catalog),
            "abi-gaps.tsv": table(gaps)}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true", help="regenerate only abi-*.tsv")
    p.add_argument("--replay-erc20", action="store_true", help="also recompile the archived solc reference")
    args = p.parse_args()
    report = render(*inputs(args.replay_erc20))
    for name, data in report.items():
        path = OUT / name
        if args.write:
            path.write_bytes(data.encode())
        elif path.read_bytes() != data.encode():
            raise SystemExit(f"ABI report mismatch in {path}")
    print(report["abi-summary.tsv"], end="")


if __name__ == "__main__":
    main()

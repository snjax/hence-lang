"""Make a local, reproducible research archive after fresh Lean compilation and replay."""
import argparse
from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
WORK = ROOT / ".work"
TRUSTED_FORMAT = 22  # add the two-token pool with internal shares
# Version the compiler-only extensions separately from the shared trusted suite.
MARKET_PROJECT_FORMAT = 4
MARKET_PROJECT_SOURCES = {1: "examples/fixed/MarketProfiled.json", 2: "examples/fixed/MarketReplay.json",
                          3: "examples/fixed/MarketReplay.json", 4: "examples/fixed/MarketReplay.json"}
MARKET_PROJECT_SCOPES = {
    1: " and the profiled LiquidityMarket project with interleaved token calls",
    2: " and the LiquidityMarket project with interleaved token calls and two receipt and gas replays",
    3: " and LiquidityMarket with symbolic deployments, admitted requests and two checked receipt histories",
    4: " and LiquidityMarket with symbolic deployments, general settlement and two checked receipt histories",
}
MARKET_PROJECT_SOURCE = MARKET_PROJECT_SOURCES[MARKET_PROJECT_FORMAT]
MARKET_PROJECT_SCOPE = MARKET_PROJECT_SCOPES[MARKET_PROJECT_FORMAT]
SHARE_POOL_FORMAT = 3
SHARE_POOL_SOURCE = "examples/fixed/SharePool.lean"
SHARE_POOL_RULES = "examples/fixed/SharePool.rules"
SHARE_POOL_REQUESTS = "bench/results/share_pool_compilers/strict/requests.json"
SHARE_POOL_SCOPE = " and scoped SharePool allowance histories"
SHARE_POOL_LINKED_SCOPE = " and scoped SharePool histories with certified tokens, swap and liquidity bounds"
SHARE_POOL_CALLBACK_SCOPE = SHARE_POOL_LINKED_SCOPE + " and callback isolation"
SHARE_POOL_SCOPES = {1: SHARE_POOL_SCOPE, 2: SHARE_POOL_LINKED_SCOPE, 3: SHARE_POOL_CALLBACK_SCOPE}
FIXED_V3 = {"Settings-native", "Bounds-z3", "Bounds-cvc5"}
FIXED_LINK = ("CountCache-native", "Count-native")  # client, provider
FIXED_V4 = FIXED_V3.union(FIXED_LINK)
FIXED_ASSUMED = "FixedAssumed/FixedAssumed.lean"
TOKEN_CLIENT = "Collection-native"
TOKEN_LINK = "TokenLink/TokenLink.lean"
TOKEN_SOURCE = "examples/fixed/Collection.lean"
TOKEN_IMAGES = ("backend/token.creation.hex", "backend/token.runtime.hex")
FIXED_V6 = FIXED_V4 | {TOKEN_CLIENT}
ROLES_CLIENT = "Portfolio-native"
ROLES_SOURCE = "examples/fixed/Portfolio.lean"
ROLES_PROOF = "FixedRoles/Portfolio.lean"
FIXED_V15 = FIXED_V6 | {ROLES_CLIENT}


class Market:
    """The pinned release format chooses the source and its proof obligations."""

    def __init__(self, version):
        self.name = "DistinctMarket" if version >= 18 else "MeasuredMarket"
        self.client = self.name + "-native"
        self.source = f"examples/fixed/{self.name}.lean"
        self.proof = f"{self.name}/{self.name}.lean"
        self.distinct = (("coinX", "coinY"),) if version >= 18 else ()
        self.sender_on_success = "f.sender ≠ f.owner" if version >= 19 else None
        self.funded = version >= 20
        self.assumptions = [
            "Successful creation, a non-precompile client and direct client calls.",
            "Both constructor-selected token addresses must satisfy Remote.pins.",
            "Token accounting requires Calls.Aligned on the initial peer ledger "
            "and Calls.Separated for all observed keys."]
        if version == 17:
            self.assumptions.append("Product bounds apply to successful swaps with distinct tokens "
                                    "and a sender different from the pool.")
        if version == 18:
            self.assumptions.append("Product bounds apply to successful swaps with a sender different from the pool.")

    def separations(self):
        return [dict(property="Timed.DeployedApart", left=left, right=right) for left, right in self.distinct]


MARKET = Market(TRUSTED_FORMAT)
# Fixed by the release, independently of the emitted ABI and pricing plan.
MARKET_PRODUCTS = (("sellX", "coinX", "coinY", "997", "1000"),
                   ("sellY", "coinY", "coinX", "997", "1000"))
FIXED_BY_VERSION = {3: FIXED_V3, 4: FIXED_V4, 5: FIXED_V4,
                    **dict.fromkeys(range(6, 15), FIXED_V6),
                    15: FIXED_V15,
                    **{v: FIXED_V15 | {Market(v).client} for v in range(16, TRUSTED_FORMAT + 1)}}
COMPILER_SCOPES = {
    2: "Scalar and certified peer compiler certificate suite",
    3: "Scalar, Fixed and certified peer compiler certificate suite",
    4: "Scalar, Fixed, certified peer and linked Fixed compiler certificate suite",
    5: "Scalar, Fixed, certified peer, linked and conditional Fixed compiler certificate suite",
    6: "Scalar, Fixed, certified peer, getter, conditional bound and ERC20 link certificate suite",
    7: "Compiler certificates including two-sided exchange rounding bounds and ERC20 calls",
    8: "Compiler certificates including exchange inputs, reserve limits, rounding and ERC20 calls",
    9: "Compiler certificates including ordered ERC20 calls, swap limits and rounding bounds",
    10: "Compiler certificates including ordered ERC20 effects, swap limits and rounding bounds",
    11: "Compiler certificates including all mutable ERC20 requests and final tracked balances",
    12: "Compiler certificates including ERC20 state changes and entry-state getter values",
    13: "Compiler certificates including independent Product rules and ERC20 values and effects",
    14: "Compiler certificates including ERC20 effects, getter values and frame-entry gas bounds",
    15: "Compiler certificates including mixed provider roles and observed child state transitions",
    16: "Compiler certificates including interleaved ERC20 reads, transfers and token history",
    17: "Compiler certificates including ERC20 token history, DSL dialogues and two-sided measured product bounds",
    18: "Compiler certificates including distinct deployed token addresses and two-sided measured product bounds",
    20: "Compiler certificates including both funded measured swaps, ERC20 histories and product bounds",
    19: "Compiler certificates including distinct deployed tokens, product bounds and sender separation on success",
    21: "Compiler certificates including measured swaps and proportional liquidity with three linked tokens",
    22: "Compiler certificates including measured swaps and proportional liquidity with external and internal shares",
}
PRODUCT_SOURCE = "examples/fixed/Product.lean"
PRODUCT_RULES = "examples/fixed/Product.rules"
PRODUCT_BOUNDS_V7 = (("sellX", "x*y <= result.x*result.y && result.x*result.y < x*y + result.x"),
                  ("sellY", "x*y <= result.x*result.y && result.x*result.y < x*y + result.y"))
PRODUCT_BOUNDS = (
    ("sellX", "x + args.dx == result.x && result.y + args.minY <= y && " + PRODUCT_BOUNDS_V7[0][1]),
    ("sellY", "y + args.dy == result.y && result.x + args.minX <= x && " + PRODUCT_BOUNDS_V7[1][1]),
)
PRODUCT_SENDS = (
    ("sellX", "coinX.transferFrom(msg.sender, msg.self, args.dx), coinY.transfer(msg.sender, y - result.y)"),
    ("sellY", "coinY.transferFrom(msg.sender, msg.self, args.dy), coinX.transfer(msg.sender, x - result.x)"),
)
PROFILES = ("V1", "Liquidity", "Stable", "Flash", "TokenProxy")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def dump(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2, sort_keys=True) + "\n")


def capture(root, *argv):
    return subprocess.check_output(argv, cwd=root, text=True).strip()


def export_trace(source, target, evidence):
    # Bind all three delivered files to the checked strings, even if the
    # working directory has been edited between replay and export.
    if not (source / "scripts/LiquidityReceipts.lean.in").is_file():
        # --revision can select a local commit predating the exact proof.
        shutil.copytree(source / ".work/LiquidityTrace", target / "LiquidityTrace")
        return {"source": "examples/liquidity/traders.json", "proof": "LiquidityTrace/LiquidityTrace.lean",
                "results": "LiquidityTrace/receipts.json"}
    files = {"proof": "LiquidityTrace.lean", "receiptProof": "LiquidityReceipts.lean",
             "results": "receipts.json"}
    dest = target / "LiquidityTrace"
    dest.mkdir()
    digests = {}
    for name in files.values():
        data = (source / ".work/LiquidityTrace" / name).read_bytes()
        digests[name] = sha(data)
        (dest / name).write_bytes(data)
    if "Replayed LiquidityReceipts. SHA256 " + json.dumps(digests, sort_keys=True) not in evidence:
        raise ValueError("Missing replay or changed Liquidity receipts")
    return {"source": "examples/liquidity/traders.json", "theorem": "FormalEVM.Liquidity.Trace.receipts",
            **{key: "LiquidityTrace/" + name for key, name in files.items()}}


def export_checked(source, target, evidence, label, files, *, proof_name=None):
    src = source / ".work" / label
    if src.is_symlink() or {p.name for p in src.iterdir()} != files:
        raise ValueError(f"Incomplete {label} proof")
    if any(p.is_symlink() or not p.is_file() for p in src.iterdir()):
        raise ValueError(f"Invalid {label} file")
    data = {name: (src / name).read_bytes() for name in files}
    digests = {name: sha(raw) for name, raw in data.items()}
    if f"Replayed {proof_name or label}. SHA256 " + json.dumps(digests, sort_keys=True) not in evidence:
        raise ValueError(f"Unexpected {label} proof")
    dest = target / label
    dest.mkdir()
    for name, raw in data.items():
        (dest / name).write_bytes(raw)
    return data


def export_market(source, target, evidence):
    texts = ("LiquidityToken.fem", "Exchange.fem", "ExchangeActions.fem")
    files = {*texts, "abi.json", "creation.hex", "runtime.hex"}
    data = export_checked(source, target, evidence, "Market", files)
    if any(data[k] != (source / "examples/historical" / k).read_bytes() for k in texts):
        raise ValueError("Market source changed")
    info = {"sources": [f"Market/{k}" for k in texts], "abi": "Market/abi.json",
            "theorem": "FormalEVM.Market.delivery",
            "coverage": "34 methods and receive. Recorded histories, scoped LP slots, supported children."}
    for kind in ("creation", "runtime"):
        name = f"{kind}.hex"
        raw = bytes.fromhex(data[name].decode()[2:])
        if raw != bytes.fromhex((source / "backend" / f"market.{name}").read_text()):
            raise ValueError("Market image changed")
        info[kind] = {"bytes": len(raw), "sha256": sha(raw), "file": "Market/" + name}
    return info


def export_three_pool(source, target, evidence):
    texts = ("Contract.lean", "Assets.lean", "Liquidity.lean", "State.lean", "Math.lean", "ThreePool.fem")
    loops = ("Invariant.fem", "Reserve.fem")
    files = {*texts, *loops, "abi.json", "creation.hex", "runtime.hex"}
    data = export_checked(source, target, evidence, "ThreePool", files)
    if any(data[k] != (source / "FormalEVM/DSL/ThreePool" / k).read_bytes() for k in texts):
        raise ValueError("ThreePool source changed")
    if any(data[k] != (source / "examples/checked/solvers" / k).read_bytes() for k in loops):
        raise ValueError("ThreePool recurrence changed")
    info = {"sources": [f"ThreePool/{k}" for k in (*texts, *loops)], "abi": "ThreePool/abi.json",
            "recurrences": "FormalEVM.ThreePool.compiled",
            "peers": ["FormalEVM.ThreePool.totalWithPeers", "FormalEVM.ThreePool.totalWithInterfaces"],
            "theorem": "FormalEVM.ThreePool.lifetime",
            "coverage": "38 methods. Fresh standalone creation, supported direct histories, supported children."}
    for kind in ("creation", "runtime"):
        name = f"{kind}.hex"
        raw = bytes.fromhex(data[name].decode()[2:])
        info[kind] = {"bytes": len(raw), "sha256": sha(raw), "file": "ThreePool/" + name}
    return info


def export_three_pool_gas(source, target, evidence, pool):
    raw = export_checked(source, target, evidence, "ThreePoolGas", {"report.json"})["report.json"]
    report = json.loads(raw)
    images = {"client": {k: pool["runtime"][k] for k in ("bytes", "sha256")}}
    for role, name in (("coin", "token"), ("lp", "curve_lp")):
        path = source / "backend" / (name + ".runtime.hex")
        code = bytes.fromhex(path.read_text().removeprefix("0x"))
        images[role] = {"bytes": len(code), "sha256": sha(code)}
    if report["images"] != images:
        raise ValueError("ThreePoolGas bytecode mismatch")
    abi = json.loads((target / pool["abi"]).read_bytes())
    signatures = [m["name"] + "(" + ",".join(a["type"] for a in m["inputs"]) + ")"
                  for m in abi if m["type"] == "function"]
    rows = report["methods"]
    if (report["format"] != "fem-three-pool-gas-v3" or not report["basis"]["entryRule"]
            or len(set(signatures)) != 38 or len(signatures) != 38
            or [row["signature"] for row in rows] != signatures
            or any(row["status"] != "conditional" or type(row["frame"]) is not int
                   or row["frame"] <= 0 for row in rows)):
        raise ValueError("Incomplete ThreePoolGas coverage")
    return {"file": "ThreePoolGas/report.json", "format": report["format"],
            "sha256": sha(raw), "methods": len(rows)}


def export_inventory(source, target, evidence, label, example):
    files = {"abi.json", "source.fem", "creation.hex", "runtime.hex", "plan.json",
             "manifest.json", "InventoryBundle.lean"}
    data = export_checked(source, target, evidence, label, files)
    src = f"examples/inventory/{example}.fem"
    if data["source.fem"] != (source / src).read_bytes():
        raise ValueError("Inventory source changed")
    info = {"source": src, "abi": label + "/abi.json", "plan": label + "/plan.json",
            "proof": label + "/InventoryBundle.lean", "theorem": "InventoryBundle.delivered"}
    for kind in ("creation", "runtime"):
        path = kind + ".hex"
        raw = bytes.fromhex(data[path].decode()[2:])
        info[kind] = {"bytes": len(raw), "sha256": sha(raw), "file": label + "/" + path}
    return info


def export_engines(source, target, evidence):
    import runpy
    suite = runpy.run_path(str(source / 'scripts/engine_suite.py'))
    images = {}
    for label, (engine, src) in suite["EXAMPLES"].items():
        proof, theorem = suite["PROOFS"][engine]
        data = export_checked(source, target, evidence, label, suite["files"](engine))
        raw = (source / src).read_bytes()
        if data.get("source.fem", raw) != raw:
            raise ValueError(f"source changed for {label}")
        info = {"source": src, "source_sha256": sha(raw), "engine": engine,
                "abi": label + "/abi.json", "plan": label + "/plan.json",
                "proof": label + "/" + proof, "theorem": theorem}
        for kind in ("creation", "runtime"):
            file = kind + ".hex"
            code = bytes.fromhex(data[file].decode().strip().removeprefix("0x"))
            info[kind] = {"bytes": len(code), "sha256": sha(code), "file": label + "/" + file}
        if engine == "ledger":
            if b"#print axioms observed" not in data[proof].splitlines():
                raise ValueError(f"missing ledger journal for {label}")
            info["journal"] = "LedgerBundle.observed"
        if engine == "auto":
            params = [e["inputs"] for e in json.loads(data["abi.json"]) if e["type"] == "constructor"]
            if params:
                kinds = [arg["type"] for arg in params[0]]
                if len(params) != 1 or any(t not in ("address", "uint256") for t in kinds):
                    raise ValueError(f"unexpected constructor for {label}")
                info["creation"]["append"] = {"encoding": "ABI", "types": kinds, "bytes": 32*len(kinds)}
        images[label] = info
    return images


def export_engine_upgrades(source, target, evidence):
    import runpy
    suite = runpy.run_path(str(source / "scripts/engine_suite.py"))
    migrations = {}
    for label, (first, second) in suite.get("MIGRATIONS", {}).items():
        pair = {name: sha((target / name / "manifest.json").read_bytes()) for name in (first, second)}
        retention = suite.get("RETENTION", {}).get(label)
        if retention is not None:
            if retention not in ("abi", "behavior"):
                raise ValueError(f"{label} has unknown upgrade policy")
            pair["retention"] = retention
        data = export_checked(source, target, evidence, label, {"Upgrade.lean", "pair.json"})
        if data["pair.json"] != (json.dumps(pair, sort_keys=True) + "\n").encode():
            raise ValueError(f"{label} does not bind the exported packages")
        migrations[label] = {
            "before": first, "after": second, "proof": label + "/Upgrade.lean",
            "inputs": label + "/pair.json", "theorem": "FormalEVM.AutoUpgrade.verified",
            "history": "FormalEVM.IR.Auto.Compatible.migrateVersion",
            "scope": "Storage compatibility at call boundaries. No authorization or proxy mechanism.",
        }
        if retention is not None:
            info = migrations[label]
            info["retention"] = retention
            info["scope"] += " Preserve runtime ABI, events and errors."
            if retention == "behavior":
                info["scope"] += " Retain old DSL plans on the same reads, inputs and replies."
                info["runtimeRule"] = "FormalEVM.IR.Auto.Retention.KeepsBehavior.runtime"
    return migrations


def export_allowance(source, target, evidence):
    label = "FlashAllowance"
    files = {"creation.hex", "runtime.hex", "scenario.json", "Certificate.lean"}
    data = export_checked(source, target, evidence, label, files)
    info = {"source": "examples/flash/allowance.json", "abi": "FlashClient.abi.json",
            "proof": label + "/Certificate.lean", "scenario": label + "/scenario.json",
            "theorem": "FormalEVM.Flash.Allowance.delivered"}
    for kind in ("creation", "runtime"):
        path = kind + ".hex"
        raw = bytes.fromhex(data[path].decode())
        info[kind] = {"bytes": len(raw), "sha256": sha(raw), "file": label + "/" + path}
    return info


def export_oracle(source, target, evidence, label):
    files = {"abi.json", "meter.json", "Certificate.lean", "creation.hex", "runtime.hex"}
    if label == "Pricing":
        files |= {"plan.json", "library-abi.json", "library-meter.json",
                  "library-creation.hex", "library-runtime.hex",
                  *("library-inline-"+n+".hex" for n in ("average","difference","total","ratio"))}
    data = export_checked(source, target, evidence, label, files)
    meter = json.loads(data["meter.json"])
    expected = ("0x5fbdb2315678afecb367f032d93f642f64180aa3" if label == "Pricing" else "0x"+"22"*20)
    if meter["target"] != expected or meter["assumed"] is not (label == "Proportional"):
        raise ValueError(f"Unexpected dependency for {label}")
    info = {"source": f"examples/oracle/{label}.fem", "abi": f"{label}/abi.json",
            "proof": f"{label}/Certificate.lean", "meter": f"{label}/meter.json",
            "theorem": "FormalEVM.Certificates.Adapter.certified",
            "target": meter["target"], "mode": "assumed" if meter["assumed"] else "abi"}
    if label == "Pricing":
        plan = json.loads(data["plan.json"])
        if plan != {"sender":"0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266", "nonce":0,
                    "library":expected, "client":"0xe7f1725e7734ce288f8367e1bb143e90bb3f0512"}:
            raise ValueError("Unexpected Pricing deployment")
        info.update(theorem="FormalEVM.Certificates.Adapter.program",
                    mode="certified", plan="Pricing/plan.json",
                    library={"source":"examples/libraries/PoolMath.fem",
                             "abi":"Pricing/library-abi.json", "meter":"Pricing/library-meter.json"})
    for prefix, entry in [("",info)] + ([("library-",info["library"])] if label == "Pricing" else []):
        for kind in ("creation", "runtime"):
            path = prefix + kind + ".hex"
            raw = bytes.fromhex(data[path].decode())
            entry[kind] = {"bytes": len(raw), "sha256": sha(raw), "file": label + "/" + path}
    return info


def export_library(source, target, evidence, label="PoolMath"):
    methods = ("average", "difference", "total", "ratio")
    files = {"abi.json", "meter.json", "Certificate.lean", "creation.hex", "runtime.hex",
             *(f"inline-{key}.hex" for key in methods)}
    proof = {"PoolMath": "PoolMath", "RelativeMath": "PoolMath --relative"}[label]
    data = export_checked(source, target, evidence, label, files, proof_name=proof)

    def image(path):
        raw = bytes.fromhex(data[path].decode())
        return {"bytes": len(raw), "sha256": sha(raw), "file": label + "/" + path}

    return {"source":"examples/libraries/PoolMath.fem", "abi":label + "/abi.json",
            "proof":label + "/Certificate.lean", "meter":label + "/meter.json",
            "theorem":"FormalEVM.Certificates.PoolMath.certified",
            "creation":image("creation.hex"), "runtime":image("runtime.hex"),
            "fragments":{key:image(f"inline-{key}.hex") for key in methods}}


def export_placement(source, target, evidence):
    label = "Ratio"
    methods = ("average", "difference", "total", "ratio")
    modes = ("inline","static","library")
    create = "--sender" in (source / "scripts/check.py").read_text().partition('"scripts/place.py"')[2].split(')',1)[0]
    files = {*({"plan.json"} if create else set()),
             "Certificate.lean", "abi.json", "meter.json", "library-meter.json",
             *(kind+"-"+role+".hex" for kind in modes for role in ("creation","runtime")),
             *("library-inline-"+name+".hex" for name in methods)}
    data = export_checked(source, target, evidence, label, files)
    prices = json.loads(data["meter.json"])
    if prices["method"] != "ratio" or prices["target"] != "0x5fbdb2315678afecb367f032d93f642f64180aa3":
        raise ValueError("Unexpected Ratio selection")

    def image(path):
        raw = bytes.fromhex(data[path].decode())
        return {"bytes": len(raw), "sha256": sha(raw), "file": label + "/" + path}

    return {"source":"examples/libraries/PoolMath.fem", "abi":label + "/abi.json",
            "proof":label + "/Certificate.lean", "meter":label + "/meter.json",
            "dependency":prices["target"], "method":prices["method"],
            **({"plan":label + "/plan.json", "delivery":"FormalEVM.Request.delivered",
                "history":"FormalEVM.Proof.LibraryClient.Delivery.deploy"} if create else {}),
            "theorem":"FormalEVM.Certificates.PoolMathRemote.paired",
            **{kind:{role:image(f"{kind}-{role}.hex") for role in ("creation","runtime")}
               for kind in modes}}


def export_upgrade(source, target, evidence):
    names = ("Spec1", "Spec2", "Witness1", "Witness2", "Required", "Upgrade")
    export_checked(source, target, evidence, "SumUpgrade", {name + ".lean" for name in names})
    return {"before": "SumAccount", "after": "CheckedAccount", "proof": "SumUpgrade/Upgrade.lean",
            "theorem": "FormalEVM.upgradeChecked", "scope": "code rebinding at call boundaries"}


def export_proxy(source, target, evidence):
    names = ("Spec1", "Spec2", "Witness1", "Witness2", "Required", "Upgrade", "Placement", "Plan")
    files = {name + ".lean" for name in names} | {"plan.json", "Implementations.abi.json", "Proxy.abi.json"}
    files.update(role + "." + kind + ".hex" for role in ("First", "Second", "Proxy")
                 for kind in ("creation", "runtime"))
    export_checked(source, target, evidence, "SumProxy", files)
    return {"before": "SumAccount", "after": "CheckedAccount", "proof": "SumProxy/Plan.lean",
            "theorem": "FormalEVM.AccountBundle.prepared", "abi": "SumProxy/Proxy.abi.json",
            "plan": "SumProxy/plan.json"}


def example_sources(source):
    examples = source / "examples"
    # Each stateful example ships a matching template for Consequences.lean.
    cells = [p for p in examples.glob("*/*.fem") if p.with_suffix(".lean.in").is_file()]
    paths = sorted([*examples.glob("*.fem"), *cells])
    if len({p.stem for p in paths}) != len(paths):
        raise ValueError("Release examples have duplicate names")
    return paths


def linked_package(folder):
    """Snapshot candidate files, excluding only Lake's local build metadata."""
    if folder.is_symlink() or not folder.is_dir():
        raise ValueError(f"Invalid linked directory {folder}")
    files = {}

    def visit(path):
        for p in sorted(path.iterdir()):
            if path == folder and p.name in (".lake", "lake-manifest.json"):
                continue
            if p.is_symlink() or p.name in (".work", ".lake", "__pycache__"):
                raise ValueError(f"Invalid linked package entry {p}")
            if p.is_dir():
                visit(p)
            elif p.is_file():
                files[p.relative_to(folder).as_posix()] = p.read_bytes()
            else:
                raise ValueError(f"Unexpected linked package entry {p}")

    visit(folder)
    if not all(any(k.endswith(ext) for k in files) for ext in (".lean", ".hex", ".json")):
        raise ValueError(f"Incomplete linked package {folder}")
    return files


def linked_evidence(label, files):
    table = {name: sha(data) for name, data in files.items()}
    digest = sha(json.dumps(table, sort_keys=True).encode())
    return f"Replayed {label}. Tree SHA256 {digest}"


def write_linked(folder, files):
    for name, data in files.items():
        path = folder / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)


def export_linked(source, target, evidence):
    bundles = {}
    for profile in PROFILES:
        label = "Linked" + profile
        files = linked_package(source / ".work" / label)
        line = linked_evidence(label, files)
        if line not in evidence:
            raise ValueError(f"Missing replay or changed {label} package")
        write_linked(target / label, files)
        bundles[profile] = {"directory": label, "files": len(files), "tree_sha256": line.split()[-1]}
    return bundles


def export(source, target, revision, evidence, *, linked=False):
    """Output only the images consumed by the proof run. No working-tree inputs."""
    target.mkdir()
    abi = json.loads(capture(source, "lake", "env", "lean", "--run", "scripts/ABI.lean"))
    for name, entries in abi.items():
        dump(target / (name + ".abi.json"), entries)
    entries = {}
    for name in ("add", "sub", "mul", "div", "token", "v1", "stable", "flash", "liquidity", "flash_client", "flash_grant"):
        src = source / (".work" if name in ("add", "sub", "mul", "div", "flash_grant") else "backend")
        entries[name] = (src / (name + ".creation.hex"), src / (name + ".runtime.hex"))
    for path in sorted((source / "FormalEVM/Upgrade").glob("*.init.hex")):
        name = path.name.split(".")[0]
        entries[name] = (path, path.with_name(name + ".runtime.hex"))
    images = {}
    trace = export_trace(source, target, evidence)
    name = "FixedStableB"
    dest = target / name
    shutil.copytree(source / ".work" / name, dest)
    info = {"abi": name + "/abi.json", "source": "examples/tokens/StableB.fem",
            "checks": name + "/manifest.json"}
    profile = json.loads((dest / "manifest.json").read_text())
    if "FormalEVM.Stable.Creation.checkedStableB" not in profile["axioms"]:
        raise ValueError("Missing 18/6/6 history theorem")
    for label in ("creation", "runtime"):
        raw = bytes.fromhex((dest / f"{label}.hex").read_text().strip().removeprefix("0x"))
        if not raw or sha(raw) != profile["sha256"][label]:
            raise ValueError(f"Incorrect {name} {label}")
        info[label] = {"bytes": len(raw), "sha256": sha(raw), "file": f"{name}/{label}.hex"}
    images[name] = info
    for path in example_sources(source):
        folder = source / ".work" / path.stem
        dest = target / path.stem
        dest.mkdir()
        for filename in ("Certificate.lean", "creation.hex", "runtime.hex", "inline.hex", "abi.json", "meter.json"):
            shutil.copyfile(folder / filename, dest / filename)
        info = {"meter": f"{path.stem}/meter.json", "abi": f"{path.stem}/abi.json", "source": path.relative_to(source).as_posix()}
        if path.parent != source / "examples":
            proof = "Consequences.lean"
            shutil.copyfile(folder / proof, dest / proof)
            info["properties"] = f"{path.stem}/{proof}"
        for label in ("creation", "runtime", "inline"):
            raw = bytes.fromhex((dest / f"{label}.hex").read_text().strip().removeprefix("0x"))
            if not raw:
                raise ValueError(path)
            info[label] = {"bytes": len(raw), "sha256": sha(raw), "file": f"{path.stem}/{label}.hex"}
        images[path.stem] = info
    for name, files in entries.items():
        info = {}
        for label, file in zip(("creation", "runtime"), files):
            raw = bytes.fromhex(file.read_text().strip().removeprefix("0x"))
            if not raw:
                raise ValueError(file)
            (target / f"{name}.{label}.hex").write_text("0x" + raw.hex() + "\n")
            info[label] = {"bytes": len(raw), "sha256": sha(raw), "file": f"{name}.{label}.hex"}
        if name in ("add", "sub", "mul", "div", "token", "v1", "stable", "flash", "liquidity", "flash_client", "flash_grant"):
            info["abi"] = ("FlashClient" if name in ("flash_client", "flash_grant") else name.capitalize()) + ".abi.json"
            if not (target / info["abi"]).is_file():
                raise ValueError(info["abi"])
        if name == "liquidity":
            info["coverage"] = "Liquidity.certified, 12 methods, fixed asset profiles and scoped storage keys"
        if name == "flash_client":
            info["coverage"] = "Flash.Client.verified with no initial approval. See Flash.Creation.noLoans."
        if name == "flash_grant":
            info["coverage"] = "Flash.Grant.bootstrap at 20, approved 31 on token 30 for lender 256. Fixed constructor budget."
        images[name] = info
    additions = {}
    if linked:
        additions["linked"] = export_linked(source, target, evidence)
    if "scripts/library.py" in (source / "scripts/check.py").read_text():
        images["PoolMath"] = export_library(source, target, evidence)
    if '"--relative"' in (source / "scripts/check.py").read_text():
        images["RelativeMath"] = export_library(source, target, evidence, "RelativeMath")
    if (source / "scripts/oracle_library.py").is_file():
        images["Pricing"] = export_oracle(source, target, evidence, "Pricing")
    if "scripts/oracle.py" in (source / "scripts/check.py").read_text():
        for label in ("Quote", "Proportional"):
            images[label] = export_oracle(source, target, evidence, label)
    if "scripts/place.py" in (source / "scripts/check.py").read_text():
        additions["placements"] = {"Ratio": export_placement(source, target, evidence)}
    if '"scripts/verify_market.py"' in (source / "scripts/check.py").read_text():
        images["Market"] = export_market(source, target, evidence)
    if '"scripts/verify_three_pool.py"' in (source / "scripts/check.py").read_text():
        images["ThreePool"] = export_three_pool(source, target, evidence)
        if '"scripts/three_pool_gas.py"' in (source / "scripts/check.py").read_text():
            pool = images["ThreePool"]
            pool["gas"] = export_three_pool_gas(source, target, evidence, pool)
    if (source / "scripts/test_inventory.py").is_file():
        for label in ("InventorySingle", "InventoryPair", "InventoryWarehouse"):
            example = "Warehouse" if label == "InventoryWarehouse" else "Inventory"
            images[label] = export_inventory(source, target, evidence, label, example)
    migrations = {}
    if (source / "scripts/engine_suite.py").is_file():
        images.update(export_engines(source, target, evidence))
        migrations.update(export_engine_upgrades(source, target, evidence))
    if (source / "scripts/allowance.py").is_file():
        images["FlashAllowance"] = export_allowance(source, target, evidence)
    if (source / "scripts/account_upgrade.py").is_file():
        migrations["SumUpgrade"] = export_upgrade(source, target, evidence)
    if (source / "scripts/account_proxy.py").is_file():
        migrations["SumProxy"] = export_proxy(source, target, evidence)
    if migrations:
        additions["migrations"] = migrations
    dump(target / "manifest.json", {
        **additions,
        "commit": revision, "toolchain": (source / "lean-toolchain").read_text().strip(),
        "scope": "Cancun subset. See README.md for assumptions and coverage by artifact.",
        "traces": {"LiquidityTrace": trace},
        "images": images, "checks": evidence,
    })


def verify_linkers(source, linked):
    if not (source / "scripts/check_linked.py").is_file():
        if linked:
            raise SystemExit("Selected revision has no deployment linker suite")
        return []
    evidence = []
    args = [sys.executable, "-u", "scripts/check_linked.py"] + (["--linked"] if linked else [])
    with subprocess.Popen(args, cwd=source, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True) as run:
        for line in run.stdout:
            print(line, end="", flush=True)
            if re.fullmatch(r"Replayed Linked\w+\. Tree SHA256 [0-9a-f]{64}", line.strip()):
                evidence.append(line.strip())
        if run.wait():
            raise SystemExit("Deployment linker checks failed")
    expected = ["Linked" + profile + "." for profile in PROFILES] if linked else []
    if sorted(line.split()[1] for line in evidence) != sorted(expected):
        raise SystemExit("Incomplete deployment linker replay")
    return evidence


@contextmanager
def bench_tools(source, *, compiler_only):
    """Stage only the tools required by the selected, freshly extracted Git source."""
    if compiler_only or not (source / "scripts/test_auto_select.py").is_file():
        yield
        return
    # The host supplies bytes only. Pins come from the selected revision,
    # never from a supplied release bundle or the checkout's toolchain.
    pins = runpy.run_path(str(source / "bench/toolchain.py"))["TOOLS"]
    names = ["anvil"]
    if os.environ.get("FIXED_ANVIL") == "1":
        # The extended live tests also call toolchain.activate().
        names.extend(("solc", "solar", "lithe"))
    work = source / ".work"
    work.mkdir()
    target = work / "bench"
    target.mkdir()
    path = os.environ["PATH"]
    try:
        for name in names:
            cache = WORK / "bench" / name
            binary = target / name
            if not cache.is_file():
                raise ValueError(f"Missing {cache}. Run python3 bench/toolchain.py for the selected revision")
            shutil.copyfile(cache, binary)
            if sha(binary.read_bytes()) != pins[name][1]:
                raise ValueError(f"Incorrect SHA256 for {cache} at the selected revision")
            binary.chmod(0o755)
        os.environ["PATH"] = str(target) + os.pathsep + path
        yield
    finally:
        os.environ["PATH"] = path
        shutil.rmtree(target)


def verify_three_pool_journals(source, evidence):
    """Reuse the standalone proof bytes without adding peers to the exported package."""
    with TemporaryDirectory(dir=source / ".work") as tmp:
        export_three_pool(source, Path(tmp), evidence)
        package = Path(tmp) / "ThreePool"
        for name in ("curve_lp.runtime.hex", "token.runtime.hex"):
            shutil.copyfile(source / "backend" / name, package / name)
        cases = ["queries", "empty", "owner"]
        cases.extend(name for name in ("exhaustion", "child_gas", "payout_gas", "access")
                     if (source / f"scripts/test_three_pool_{name}.py").is_file())
        for case in cases:
            script = f"scripts/test_three_pool_{case}.py"
            print(f"Checking {script}", flush=True)
            subprocess.run([sys.executable, "-B", script, package], cwd=source, check=True)


def verify_source(source, *, linked=False):
    evidence = []
    with subprocess.Popen([sys.executable, "-u", "scripts/check.py", "--bundle"], cwd=source,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True) as run:
        for line in run.stdout:
            print(line, end="", flush=True)
            if line.startswith("'FormalEVM.") or line.startswith("ADD →") or line.startswith("Replayed "):
                evidence.append(line.strip())
        if run.wait():
            raise SystemExit("Source checks failed")
    if not evidence or not re.fullmatch(r"Replayed \d+ local modules", evidence[-1]):
        raise SystemExit("Missing Lean replay")
    # Earlier --revision targets do not have the live ownership suite.
    if linked and (source / "scripts/test_three_pool_owner.py").is_file():
        verify_three_pool_journals(source, evidence)
    evidence.extend(verify_linkers(source, linked))
    return sorted(set(evidence))


def inventory(root):
    return {p.relative_to(root).as_posix(): sha(p.read_bytes()) for p in sorted(root.rglob("*"))
            if p.is_file() and not {".lake", ".work", "__pycache__"}.intersection(p.parts[len(root.parts):])}


def profiles(parser):
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--linked", action="store_true", help="include all five deployment bundles")
    mode.add_argument("--compiler-only", action="store_true",
                      help="only run compiler certificate suite (requires --trusted)")
    parser.add_argument("--trusted", action="store_true",
                        help="include native, Z3 and cvc5 certificates with trust reports")
    args = parser.parse_args()
    if args.compiler_only and not args.trusted:
        parser.error("--compiler-only requires --trusted")
    return args


def fixed_link_record(root):
    """Bind the composition to its report, separate ABI-only client and provider image."""
    client, peer = FIXED_LINK
    proof = "FixedLink/FixedLink.lean"
    report = proof + ".trust.json"
    files = {name: sha((root / name).read_bytes()) for name in (proof, report)}
    audit = json.loads((root / report).read_bytes())
    if (not isinstance(audit, dict) or audit.get("sourceProofSHA256") != files[proof]
            or audit.get("policy") != "native" or audit.get("theorem") != "FormalEVM.Request.delivered"):
        raise ValueError("Fixed link trust report does not cover the delivered proof")
    rows = audit.get("additional")
    if not isinstance(rows, list) or any(
            not isinstance(r, dict) or r.get("provider") != "native_decide" or
            not isinstance(r.get("name"), str) for r in rows):
        raise ValueError("Unexpected Fixed link dependencies")
    scopes = {".".join(r["name"].split(".")[:2]) for r in rows}
    if scopes != {"FormalEVM.Client", "FormalEVM.Provider", "FormalEVM.FixedLink"}:
        raise ValueError("Missing or unexpected Fixed link proof namespace")
    if not any(r["name"].startswith("FormalEVM.FixedLink.values._native.native_decide.") for r in rows):
        raise ValueError("Missing Fixed getter value fact")
    conditions = json.loads((root / client / "assumptions.json").read_bytes())
    if (not isinstance(conditions, dict) or conditions.get("profile") != "abi-only"
            or conditions.get("requires") != "Coverage.SupportedSeries"
            or conditions.get("totality") != "Timed.TotalWithPeers"
            or not isinstance(conditions.get("staticcalls"), list) or not conditions["staticcalls"]):
        raise ValueError("Missing Fixed client assumptions")

    def runtime_hash(label):
        image = (root / label / "runtime.hex").read_text().strip().removeprefix("0x")
        return sha(bytes.fromhex(image))

    return dict(client=client, peer=peer, policy="native", theorem=audit["theorem"],
                proof=proof, report=report, files=files, facts={"native_decide": len(rows)},
                clientAssumptions=conditions, clientRuntimeSha256=runtime_hash(client),
                peerRuntimeSha256=runtime_hash(peer), totality="Timed.TotalWithCatalog",
                values="Batch.Local.GetterValues", assumptions=[
                    "The constructor-selected address must contain the certified provider runtime.",
                    "The provider address must not be a precompile.",
                    "At each read, provider storage must represent its DSL state under the verified layout "
                    "(Surface.Represents) for the getter value guarantee."],
                availability="Successful reads return the getter's encoded value. Success is not guaranteed.")


def fixed_roles_record(root, source):
    """Summarize the mixed-role delivery. Full replay independently rebuilds every byte."""
    proof = ROLES_PROOF
    report = proof + ".trust.json"
    files = {path: sha((root / path).read_bytes()) for path in (proof, report)}
    audit = json.loads((root / report).read_bytes())
    if (not isinstance(audit, dict) or audit.get("sourceProofSHA256") != files[proof]
            or audit.get("policy") != "native" or audit.get("theorem") != "FormalEVM.Request.delivered"):
        raise ValueError("Invalid mixed role trust report")
    rows = audit.get("additional")
    if not isinstance(rows, list) or any(
            not isinstance(r, dict) or r.get("provider") != "native_decide"
            or not isinstance(r.get("name"), str) for r in rows):
        raise ValueError("Unexpected mixed role dependencies")
    names = [r["name"] for r in rows]
    if ({".".join(n.split(".")[:2]) for n in names} !=
            {"FormalEVM.Client", "FormalEVM.Peer0", "FormalEVM.RoleLink"} or
            not all(any(n.startswith(f"FormalEVM.RoleLink.{tag}._native.native_decide.") for n in names)
                    for tag in ("serves0", "serves1", "values0", "effects1"))):
        raise ValueError("Missing mixed role dependencies")
    conditions = json.loads((root / ROLES_CLIENT / "assumptions.json").read_bytes())
    if (not isinstance(conditions, dict) or conditions.get("profile") != "abi-only" or
            conditions.get("requires") != "Coverage.SupportedSeries" or
            conditions.get("totality") != "Timed.TotalWithPeers" or
            conditions.get("acknowledgement") != "true-only" or
            not conditions.get("calls") or not conditions.get("staticcalls")):
        raise ValueError("Missing mixed client assumptions")

    def images(creation, runtime):
        def digest(path):
            return sha(bytes.fromhex(path.read_text().strip().removeprefix("0x")))
        return dict(creationSha256=digest(creation), runtimeSha256=digest(runtime))

    def package(label):
        return images(root / label / "creation.hex", root / label / "runtime.hex")

    return dict(client=ROLES_CLIENT, clientImages=package(ROLES_CLIENT), clientAssumptions=conditions,
                roles={"counter": package(FIXED_LINK[1]), "token": images(*(source / p for p in TOKEN_IMAGES))},
                proof=proof, files=files, policy="native", theorem=audit["theorem"],
                facts={"native_decide": len(rows)}, observations="Timed.ThreadedRoles",
                assumptions=["The selected addresses must have the certified code and satisfy Remote.pins.",
                             "Getter values require represented peer storage. Token effects require valid "
                             "tracked balances and separated storage keys."],
                availability="The certificate covers observed calls including rollback. Success is not guaranteed.")


def fixed_assumed_record(root):
    """Bind one conditional history theorem to the ABI-only client, independently of FixedLink."""
    client = FIXED_LINK[0]
    proof = FIXED_ASSUMED
    report = proof + ".trust.json"
    sidecar = proof + ".assumptions.json"
    files = {name: sha((root / name).read_bytes()) for name in (proof, report, sidecar)}
    theorem = "FormalEVM.Request.delivered"
    conditions = dict(theorem=theorem, sourceProofSHA256=files[proof], expression="saved", maximum=100,
                      scope="supported-direct-histories", assumptions=[
                          dict(signature="count()", target="any", arguments="any",
                               reply="successful uint256", maximum=100)])

    def exact(side, expected):
        # Compare canonical bytes too, so duplicate keys and non-integer bounds fail.
        return files[side] == sha((json.dumps(expected, indent=2, sort_keys=True) + "\n").encode())

    if not exact(sidecar, conditions):
        raise ValueError("Unexpected conditional Fixed bound, proof or reply assumptions")
    # The bound uses only omega in addition to the existing native deployment facts.
    package = root / client
    audit = json.loads((package / "trust.json").read_bytes())
    if (not isinstance(audit, dict) or audit.get("theorem") != theorem or audit.get("policy") != "native"
            or "sourceProofSHA256" in audit or not exact(report, dict(audit, sourceProofSHA256=files[proof]))):
        raise ValueError("Conditional Fixed trust report differs from client facts or proof")
    rows = audit.get("additional")
    if not isinstance(rows, list) or not rows or any(
            not isinstance(r, dict) or r.get("provider") != "native_decide"
            or not isinstance(r.get("name"), str) or not r["name"].startswith("FormalEVM.FixedRequest.")
            for r in rows):
        raise ValueError("Unexpected conditional Fixed trust dependencies")
    abi = json.loads((package / "assumptions.json").read_bytes())
    calls = abi.get("staticcalls") if isinstance(abi, dict) else None
    if (not isinstance(calls, list) or len(calls) != 1 or not isinstance(calls[0], dict)
            or calls[0].get("method") != "count" or calls[0].get("args") != []
            or abi.get("profile") != "abi-only" or abi.get("requires") != "Coverage.SupportedSeries"
            or abi.get("totality") != "Timed.TotalWithPeers"):
        raise ValueError("Unexpected conditional Fixed client assumptions")
    inputs = {name: sha((package / name).read_bytes()) for name in
              ("creation.hex", "runtime.hex", "abi.json", "assumptions.json", "trust.json")}
    return dict(client=client, policy="native", theorem=theorem, property="Timed.AssumedProperty",
                proof=proof, report=report, sidecar=sidecar, files=files, inputs=inputs,
                clientAssumptions=abi, conditions=conditions, facts={"native_decide": len(rows)},
                availability="Successful replies are bounded by assumption. Success is not guaranteed.")


FRAME_FUNDING = ("Sufficient gas at client frame entry for valid inputs, "
                 "free lock, permitted writes, available call depth and successful token predictions "
                 "under Calls.Ready and the stated key conditions. Excludes transaction overhead.")
SWAPS = ("sellX(uint256,uint256)", "sellY(uint256,uint256)")


def frame_schedule(body, client, scope, *, measured=False):
    """Read only decimal literals and demand their exact statement at the binding.
    The independently pinned compiler must prove the same values on replay."""
    if measured:
        reads, moves = [], list(SWAPS)
    elif scope == "Client":
        reads, moves = ["balance()"], ["collect(uint256)"]
    else:
        reads, moves = [], ["supply(uint256,uint256)", *SWAPS]
    values = re.findall(r"^      = some (\[[0-9, ]*\])(?: ∧)?$", body, re.M)
    if len(values) != 2 or body.count("def funded (") != 1:
        raise ValueError("Missing or ambiguous ERC20 frame schedule")
    costs = {}
    for signatures, value in zip((reads, moves), values, strict=True):
        amounts = json.loads(value)
        if (len(amounts) != len(signatures) or any(type(k) is not int or k <= 0 for k in amounts)
                or value != str(amounts)):
            raise ValueError("Invalid ERC20 frame schedule")
        costs.update(zip(signatures, amounts, strict=True))
    definition = f"""
def funded (c : Bytes) (router : IR.Bucket.Plan) (inv : {client}.State → Prop) : Prop :=
  let pre := Eventful.Ready (fun a => Words {scope}.slots a ∧ inv a) {scope}.slots
  ∃ (ri mi : List Nat) (rt : List Remote.Hint) (mt : List Remote.Sequence.Trace),
    let reads := pick {client}.methods ri
    let moves := pick {client}.methods mi
    reads.map (·.header.canonical) = {json.dumps(reads)} ∧
    moves.map (·.header.canonical) = {json.dumps(moves)} ∧
    Timed.Calls.readRows c router pre {scope}.slots reads rt ∧
    Timed.Calls.moveRows c router pre {scope}.slots moves mt ∧
    Timed.Calls.readCosts router reads (infer_interfaces {client}.methods using {scope}.slots) rt
      = some {values[0]} ∧
    Timed.Calls.moveCosts router moves (infer_call_groups {client}.methods using {scope}.slots) mt
      = some {values[1]}
"""
    return definition, costs


def bound_token_effects(body, package, source, *, delivery, client, scope, calls, version):
    """Pin the conjunction in the delivered proposition before independent replay."""
    def literal(path):
        return list(bytes.fromhex(path.read_text().strip().removeprefix("0x")))

    boot, code = (literal(package / name) for name in ("creation.hex", "runtime.hex"))
    init, peer = (literal(source / name) for name in TOKEN_IMAGES)
    # A matching expression in a helper lemma or comment must not substitute
    # for the conjunct in the public statement with the same client and peer.
    reads = "" if version < 12 else f"""    Timed.BoundTokenValues {code} router {client}.methods groups {scope}.slots
      (Views.ready {scope}.slots inv) requests targets ∧
"""
    definition, limits = frame_schedule(body, client, scope) if version >= 14 else ("", {})
    funding = f"    funded {code} router inv ∧\n" if limits else ""
    expected = f"""
def initToken : Bytes := {init}
def peer : Bytes := {peer}
{definition}def {delivery} : Prop :=
  ∃ p inv router groups,
    Timed.Certified {boot} {code} p {client}.init {scope}.slots inv router
      {scope}.events {client}.methods groups (Views.ready {scope}.slots inv) ∧
    (∀ a, inv a → {scope}.condition a) ∧
    FixedPeers targets {client}.methods ∧ Interfaces requests {client}.methods ∧
    TokenPeer.Installed initToken peer ∧ Token.Implements peer ∧
    TokenPeer.Effects requests peer ∧ Remote.Local.Serves requests peer ∧
    Timed.BoundTokenEffects {code} router {client}.methods groups {scope}.slots
      (Views.ready {scope}.slots inv) requests targets ∧
{reads}{funding}    Timed.TotalWithCatalog {boot} {code} p {client}.init {scope}.slots inv router
      {client}.methods groups (Views.ready {scope}.slots inv) targets [peer]
#eval IO.println ("ABI " ++ {scope}.abi.json.compress)
"""
    if (not all((boot, code, init, peer)) or body.count(expected) != 1
            or body.count(f"def {delivery} : Prop :=") != 1
            or f"theorem delivered : {delivery} := TokenLink.verified" not in body.splitlines()):
        claim = "Timed.BoundTokenEffects" + (" and Timed.BoundTokenValues" if version >= 12 else "")
        raise ValueError(f"Missing or mismatched {claim} in {client} {delivery}")
    record = dict(property="Timed.BoundTokenEffects", methods=[c["name"] for c in calls],
                guarantee="On successful direct calls from a valid client state, all mutable ERC20 requests "
                          "are checked in order and the final tracked balances reflect their debits and credits. "
                          "Calls.Covered follows from the inferred targets and touched keys.",
                requires="Calls.Ready requires distinct client and token addresses, peers outside precompiles, "
                         "certified token code, reachable initial token states and storage representation. "
                         "Calls.Separated requires each touched token key to be separate from the other "
                         "tracked keys on that token.",
                views="Read-only methods issue no mutable requests. This property does not establish view results.")
    if version >= 12:
        record.update(readProperty="Timed.BoundTokenValues",
                      views="For successful direct calls to methods satisfying NoSends, every returned "
                            "ERC20 word agrees with the entry token state under Calls.Ready for the read "
                            "keys. This also binds the client result to replay of those answers. "
                            "No Calls.Separated assumption is required for reads.")
    if limits:
        record.update(frameGas=limits, funding=FRAME_FUNDING)
    return record


def token_dependencies(path, proof=None):
    theorem = "FormalEVM.Request.delivered"
    raw = path.read_bytes()
    audit = json.loads(raw)
    if (not isinstance(audit, dict) or audit.get("theorem") != theorem or audit.get("policy") != "native"
            or audit.get("standard") != ["Classical.choice", "Quot.sound", "propext"]
            or audit.get("sourceProofSHA256") != proof
            or raw != (json.dumps(audit, sort_keys=True, indent=2) + "\n").encode()):
        raise ValueError("Unexpected token trust report or proof digest")
    rows = audit.get("additional")
    if not isinstance(rows, list) or not rows or any(
            not isinstance(r, dict) or r.get("provider") != "native_decide" or not r.get("claim")
            or not isinstance(r.get("name"), str) for r in rows):
        raise ValueError("Unexpected token link dependencies")
    return [r["name"] for r in rows]


def market_products():
    return [dict(property="Timed.ProductHistory", method=name, input=src, output=dst,
                 fee=int(fee), scale=int(scale)) for name, src, dst, fee, scale in MARKET_PRODUCTS]


def network_claims(source):
    """Select the required proposition from the pinned compiler, never the candidate proof."""
    generator = source / "scripts/fixed_roles.py"
    return generator.is_file() and "Timed.FixedNetwork.Deployments " in generator.read_text()


def measured_market_record(root, source, version=TRUSTED_FORMAT):
    """Check the two-token history in the public statement before independent replay."""
    if not 16 <= version <= TRUSTED_FORMAT:
        raise ValueError("Unexpected market format")
    cfg = Market(version)
    package = root / cfg.client
    report = cfg.proof + ".trust.json"
    files = {name: sha((root / name).read_bytes()) for name in (cfg.proof, report)}
    client = token_dependencies(package / "trust.json")
    linked = token_dependencies(root / report, files[cfg.proof])
    # Both roles need an ABI check and a service bound. The catalog check is
    # what permits token accounting across successive transactions.
    facts = ["certified", "destinations", "entries", "entries", "entries", "wired"]
    roles = ["catalog", "effects0", "effects1"]
    if cfg.funded:
        roles.extend(["schedule"] * 4)
    roles.extend(["serves0", "serves1"])

    def matches(names, namespace, tags):
        return len(names) == len(tags) == len(set(names)) and all(
            name.startswith(f"FormalEVM.{namespace}.{tag}._native.native_decide.")
            for name, tag in zip(names, tags))

    if (not matches(client, "FixedRequest", facts)
            or linked[:len(client)] != [n.replace(".FixedRequest.", ".Client.") for n in client]
            or not matches(linked[len(client):], "RoleLink", roles)):
        raise ValueError(f"Missing or mismatched {cfg.name} client, catalog or ERC20 facts")

    # Reads inside a mutable method are indexed among all steps. The third
    # read must observe the input token after transferFrom, not the old value.
    conditions = json.loads((package / "assumptions.json").read_bytes())
    if (not isinstance(conditions, dict) or conditions.get("profile") != "abi-only"
            or conditions.get("requires") != "Coverage.SupportedSeries"
            or conditions.get("totality") != "Timed.TotalWithPeers"
            or conditions.get("acknowledgement") != "true-only" or conditions.get("staticcalls") != []
            or not isinstance(conditions.get("calls"), list) or len(conditions["calls"]) != 2):
        raise ValueError(f"Unexpected {cfg.name} assumptions")
    read = ("balanceOf(address)", 0x70a08231, ["self"])
    pull = ("transferFrom(address,address,uint256)", 0x23b872dd, ["sender", "self", "arg0"])
    send = ("transfer(address,uint256)", 0xa9059cbb, ["sender", "temp8"])
    for i, name in enumerate(("sellX", "sellY")):
        call = conditions["calls"][i]
        expected = [(i, *read), (1 - i, *read), (i, *pull), (i, *read), (1 - i, *send)]
        if (not isinstance(call, dict) or call.get("name") != name
                or json.dumps(call.get("reads")) != json.dumps([0, 1, 3])
                or not isinstance(call.get("following"), list)
                or json.dumps([(r.get("target"), r.get("signature"), r.get("tag"), r.get("args"))
                               if isinstance(r, dict) else None for r in [call, *call["following"]]])
                != json.dumps(expected)):
            raise ValueError(f"Unexpected interleaved calls in {cfg.name}.{name}")

    boot, code, init, peer = (bytes.fromhex(p.read_text().strip().removeprefix("0x")) for p in
                              (package / "creation.hex", package / "runtime.hex",
                               *(source / p for p in TOKEN_IMAGES)))
    body = (root / cfg.proof).read_text()
    ns = f"_root_.ClientDSL.{cfg.name}"
    lines = body.splitlines()
    declarations = (
        f"def targets (s : {ns}.State) : List Nat := [s.coinX, s.coinY]",
        f"def tokenInit : Bytes := {list(init)}", f"def tokenBody : Bytes := {list(peer)}",
        "def images := [tokenBody, tokenBody]", "def Delivery : Prop :=",
        "theorem delivered : Delivery := RoleLink.verified")
    constructor = f"{list(boot)} {list(code)} pc {ns}.init"
    network = (f"""    Timed.FixedNetwork.Deployments {constructor} Client.slots ic rc
      {ns}.methods gc (Views.ready Client.slots ic) ∧
""" if network_claims(source) else "")
    expected = f"""
def Delivery : Prop :=
  ∃ pc ic rc gc,
    Timed.Certified {constructor} Client.slots ic rc
      Client.events {ns}.methods gc (Views.ready Client.slots ic) ∧
    (∀ a, ic a → Client.condition a) ∧
    FixedPeers targets {ns}.methods ∧
    Routes roles targets {ns}.methods ∧
{network}    TokenPeer.Installed tokenInit tokenBody ∧
    Token.Implements tokenBody ∧
    TokenPeer.Effects role0 tokenBody ∧
    TokenPeer.Effects role1 tokenBody ∧
    Timed.TokenRoutes tokenABI tokenTargets {ns}.methods ∧
    Timed.TokenThread rc {ns}.methods gc Client.slots targets images ∧
    Timed.TokenHistory {constructor} targets images ∧
"""
    claim = "Timed.TokenHistory"
    if version >= 17:
        # Pin the entire public conjunction through its final field. A stray
        # line in another declaration is not a guarantee of Delivery.
        claim += ", Timed.DialogueHistory and both Timed.ProductHistory claims"
        history = f"{constructor} targets images {ns}.methods"
        expected += f"    Timed.DialogueHistory {history} ∧\n"
        for i, (name, src, dst, fee, scale) in enumerate(MARKET_PRODUCTS):
            expected += (f'    Timed.ProductHistory {history} {ns}.methods[{i}] "{name}" '
                         f'{ns}.State.{src} {ns}.State.{dst} {fee} {scale} ∧\n')
        if cfg.distinct:
            claim += " and Timed.DeployedApart"
            for left, right in cfg.distinct:
                expected += (f"    Timed.DeployedApart {constructor} "
                             f"{ns}.State.{left} {ns}.State.{right} ∧\n")
        if cfg.funded:
            definition, limits = frame_schedule(body, ns, "Client", measured=True)
            if body.count("def images := [tokenBody, tokenBody]\n" + definition) != 1:
                raise ValueError(f"Missing or mismatched {cfg.name} frame schedule")
            claim += " and funded"
            expected += f"    funded {list(code)} rc ic ∧\n"
        expected += f"""    Interfaces requests {ns}.methods ∧
    Remote.Services providerLaw roles images ∧
    Timed.BoundRoles rc {ns}.methods gc Client.slots targets images providerLaw ∧
    Timed.ThreadedRoles rc {ns}.methods gc Client.slots targets images providerLaw ∧
    Timed.BoundAnswers {list(code)} rc {ns}.methods gc Client.slots
      (Views.ready Client.slots ic) requests targets answers ∧
    Remote.Supplies roles images ∧
    Timed.TotalWithChecks (fun world ns => Remote.pins world ns images = true)
      {constructor} Client.slots ic rc {ns}.methods gc
      (Views.ready Client.slots ic) targets
#eval IO.println ("ABI " ++ (Lean.toJson [Client.abi.json]).compress)
"""
    if (not all((boot, code, init, peer)) or any(lines.count(d) != 1 for d in declarations)
            or body.count(expected) != 1):
        raise ValueError(f"Missing or mismatched {claim} in {cfg.name} delivery")
    token = dict(creationSha256=sha(init), runtimeSha256=sha(peer))
    record = dict(client=cfg.client, clientImages=dict(creationSha256=sha(boot), runtimeSha256=sha(code)),
                  clientAssumptions=conditions, clientFacts={"native_decide": len(client)},
                  roles={"coinX": token, "coinY": token}, proof=cfg.proof, files=files, policy="native",
                  theorem="FormalEVM.Request.delivered", facts={"native_decide": len(linked)},
                  observations="Timed.TokenThread", history="Timed.TokenHistory",
                  assumptions=cfg.assumptions,
                  availability="Observed reads and transfers include rollback. Success is not guaranteed.")
    if version >= 17:
        record["dialogue"] = "Timed.DialogueHistory"
        record["products"] = market_products()
        if cfg.distinct:
            record["distinct"] = cfg.separations()
        if cfg.sender_on_success:
            record["senderOnSuccess"] = cfg.sender_on_success
        if cfg.funded:
            record.update(frameGas=limits, funding=FRAME_FUNDING)
    return record


def fixed_token_record(root, source, version=TRUSTED_FORMAT):
    """Inventory the native link and both images. The token files live in the Git snapshot."""
    package = root / TOKEN_CLIENT
    report = TOKEN_LINK + ".trust.json"
    files = {name: sha((root / name).read_bytes()) for name in (TOKEN_LINK, report)}
    inputs = {name: sha((package / name).read_bytes()) for name in
              ("creation.hex", "runtime.hex", "abi.json", "assumptions.json", "trust.json")}
    sources = {name: sha((source / name).read_bytes()) for name in (TOKEN_SOURCE, *TOKEN_IMAGES)}
    conditions = dict(profile="abi-only", requires="Coverage.SupportedSeries",
                      totality="Timed.TotalWithPeers", acknowledgement="true-only",
                      staticcalls=[dict(name="balance", method="balanceOf", target=0,
                                        tag=0x70a08231, args=["self"], output=None)],
                      calls=[dict(name="collect", signature="transferFrom(address,address,uint256)", target=0, tag=0x23b872dd, types=["uint256"],
                                  args=["sender", "self", "arg0"], writes=[[1, "arg0"]])])
    if inputs["assumptions.json"] != sha((json.dumps(conditions, sort_keys=True, indent=2) + "\n").encode()):
        raise ValueError("Unexpected Collection requests or assumptions")

    theorem = "FormalEVM.Request.delivered"

    # Client facts are re-elaborated under Client in the joint theorem.
    client = token_dependencies(package / "trust.json")
    linked = token_dependencies(root / report, files[TOKEN_LINK])
    if version >= 14:
        if len(linked) != len(client) + 6 or any(
                not n.startswith("FormalEVM.TokenLink.verified._native.native_decide.") for n in linked[-4:]):
            raise ValueError("Missing frame schedule facts")
        linked = linked[:-4]
    if (len(linked) != len(client) + 2
            or not all(n.startswith("FormalEVM.FixedRequest.") for n in client)
            or linked[:-2] != [n.replace(".FixedRequest.", ".Client.") for n in client]
            or not linked[-2].startswith("FormalEVM.TokenLink.effects._native.native_decide.")
            or not linked[-1].startswith("FormalEVM.TokenLink.serves._native.native_decide.")):
        raise ValueError("Missing or mismatched client, token effects or service facts")

    # Fast consistency check only. Rebuilding the joint proof from Git is mandatory.
    body = (root / TOKEN_LINK).read_text()
    lines = body.splitlines()

    def image(path, name):
        data = bytes.fromhex(path.read_text().strip().removeprefix("0x"))
        if not data or lines.count(f"def {name} : Bytes := {list(data)}") != 1:
            raise ValueError(f"Token link bytecode differs for {name}")
        return sha(data)

    coverage = {}
    if version >= 11:
        coverage["boundTokenEffects"] = bound_token_effects(
            body, package, source, version=version, delivery="Delivery", client="_root_.ClientDSL.Collection",
            scope="Client", calls=conditions["calls"])
    return dict(client=TOKEN_CLIENT, peer="Token", policy="native", theorem=theorem, **coverage,
                proof=TOKEN_LINK, report=report, files=files, inputs=inputs, sources=sources,
                facts={"native_decide": len(linked) + (4 if version >= 14 else 0)}, clientAssumptions=conditions,
                clientCreationSha256=image(package / "creation.hex", "boot"),
                clientRuntimeSha256=image(package / "runtime.hex", "code"),
                peerCreationSha256=image(source / TOKEN_IMAGES[0], "initToken"),
                peerRuntimeSha256=image(source / TOKEN_IMAGES[1], "peer"),
                totality="Timed.TotalWithCatalog", effects="TokenPeer.Effects",
                assumptions=[
                    "Client histories start with successful deployment outside precompiles and use direct calls.",
                    "The constructor-selected token address must be outside precompiles and contain the exact "
                    "certified runtime. The client does not check the code at runtime.",
                    "Token deployment requires a nonzero 160-bit sender, zero value and sufficient deployment gas. "
                    "Initial representation requires Token.Apart for the sender balance.",
                    "Token effects require ABI-valid requests, a reachable token state, Token.Represents and "
                    "Token.Covers for the accessed keys at each call, including separation of writes."],
                availability="Catalog coverage includes reverts and exceptional exits. Call success is not guaranteed.")


def product_record(root, source, version=TRUSTED_FORMAT):
    """Check the identity and scope of the claims before independent rebuild."""
    if not 7 <= version <= TRUSTED_FORMAT:
        raise ValueError("Unsupported Product version")
    sources = [PRODUCT_SOURCE, *TOKEN_IMAGES]
    if version >= 13:
        # Keep the verifier's expected claims independent of the rule reader.
        # Even a parser which discards a line cannot silently weaken the release.
        lines = [line.partition("#")[0].strip() for line in (source / PRODUCT_RULES).read_text().splitlines()]
        expected = ["nondecreasing x*y", *(f"post {m} {e}" for m, e in PRODUCT_BOUNDS),
                    *(f"sends {m} {e}" for m, e in PRODUCT_SENDS)]
        if [x for x in lines if x] != expected:
            raise ValueError("Unexpected Product rules")
        sources.append(PRODUCT_RULES)
    bounds = PRODUCT_BOUNDS_V7 if version == 7 else PRODUCT_BOUNDS
    folder = root / "Product"
    package = folder / "package"
    files = inventory(folder)
    proofs = ("Property", "Post1", "Post2", "TokenLink")
    if version >= 9:
        proofs += ("Sends1", "Sends2")
    required = {"package/" + name for name in ("Certificate.lean", "Expected.lean", "Request.lean",
                "abi.json", "assumptions.json", "trust.json", "runtime.hex", "creation.hex")}
    required.update(name + suffix for name in proofs for suffix in (".lean", ".lean.trust.json"))
    if set(files) != required:
        raise ValueError("Incomplete Product certificate suite")
    assumptions = json.loads((package / "assumptions.json").read_bytes())
    if (assumptions.get("profile") != "abi-only"
            or assumptions.get("requires") != "Coverage.SupportedSeries"
            or assumptions.get("totality") != "Timed.TotalWithPeers"
            or assumptions.get("acknowledgement") != "true-only"
            or [row.get("name") for row in assumptions.get("calls", [])] != ["supply", "sellX", "sellY"]):
        raise ValueError("Unexpected Product calls or coverage")
    theorem = "FormalEVM.Request.delivered"

    def read(path):
        report = json.loads(path.read_bytes())
        if report.get("policy") != "z3" or report.get("theorem") != theorem:
            raise ValueError("Unexpected Product trust policy or theorem")
        return report

    base = read(package / "trust.json")["additional"]
    if not base or not all(row["provider"] == "native_decide" for row in base):
        raise ValueError("Unexpected Product package facts")
    facts = {}
    coverage = {}
    for name in proofs:
        filename = name + ".lean"
        report = read(folder / (filename + ".trust.json"))
        if report.get("sourceProofSHA256") != files[filename]:
            raise ValueError(f"Changed Product {name} proof")
        body = (folder / filename).read_text()
        if ((package / "Expected.lean").read_text() not in body or
                (package / "Certificate.lean").read_text().removeprefix("import Expected\n") not in body):
            raise ValueError("Product proof and package differ")
        rows = report["additional"]
        if [r for r in rows if r["name"].startswith("FormalEVM.FixedRequest.")] != base:
            raise ValueError("Product joint facts differ from package")
        extra = [r for r in rows if r not in base]
        if name == "TokenLink":
            if version >= 14 and (len(extra) != 6 or any(
                    not r["name"].startswith("FormalEVM.TokenLink.verified._native.native_decide.")
                    for r in extra[-4:])):
                raise ValueError("Missing Product frame schedule facts")
            if (len(extra) != (6 if version >= 14 else 2) or any(r["provider"] != "native_decide" or
                    not r["name"].startswith("FormalEVM.TokenLink.") for r in extra)
                    or "Timed.TotalWithCatalog " not in body or "TokenPeer.Effects requests peer" not in body):
                raise ValueError("Missing Product token coverage")
            if version >= 11:
                coverage["boundTokenEffects"] = bound_token_effects(
                    body, package, source, version=version, delivery="TokenDelivery", client="_root_.Product",
                    scope="FixedRequest", calls=assumptions["calls"])
        elif name.startswith("Sends"):
            method, expr = PRODUCT_SENDS[int(name[-1]) - 1]
            expected = (f'def relation := fixed_sends _root_.Product.State '
                        f'using _root_.Product.methods "{method}" from "{expr}"')
            if (extra or expected not in body.splitlines() or "Timed.Outgoing " not in body or
                    f'DSL.Fixed.Sends.Claim condition _root_.Product.methods "{method}" relation' not in body):
                raise ValueError("Wrong Product outgoing calls or unexpected trust facts")
            if version >= 10:
                # The independent replay also requires the same concrete images
                # and the same initial-state obligations for both directions.
                init, runtime = (list(bytes.fromhex((source / f).read_text().strip().removeprefix("0x")))
                                 for f in TOKEN_IMAGES)
                client = list(bytes.fromhex((package / "runtime.hex").read_text().strip().removeprefix("0x")))
                expected = (f'IR.Auto.Batch.Timed.TokenOutgoing {client} router _root_.Product.methods '
                            f'groups slots ready "{method}" relation sendInterfaces')
                if (expected not in body or "tokenInit = Token.init ∧ tokenImage = Token.code" not in body
                        or f"def tokenInit : EVM.Bytes := {init}" not in body.splitlines()
                        or f"def tokenImage : EVM.Bytes := {runtime}" not in body.splitlines()):
                    raise ValueError("Missing Product ordered token effects or different peer bytes")
        else:
            if not extra or any(r["provider"] != "z3" or r["result"] != "unsat" or
                                not r["name"].startswith("FormalEVM.FixedModel.") or not r["query"] or
                                sha(r["query"].encode()) != r["sha256"] for r in extra):
                raise ValueError("Missing Product solver evidence")
            if name == "Property":
                if ('fixed_measure _root_.Product.State from "x*y"' not in body
                        or "measure .nondecreasing" not in body or "Timed.ExactPeerProperty " not in body):
                    raise ValueError("Missing Product reserve invariant")
            else:
                method, expr = bounds[int(name[-1]) - 1]
                expected = (f'def relation := fixed_post _root_.Product.State from "{expr}"' if version == 7 else
                            f'def relation := fixed_call_post _root_.Product.State using _root_.Product.methods "{method}" from "{expr}"')
                if (expected not in body.splitlines() or
                        f'Product.methods "{method}" relation' not in body or "Timed.Postcondition " not in body):
                    raise ValueError("Wrong Product method or rounding bound")
        facts[name] = {k: sum(r["provider"] == k for r in rows) for k in ("native_decide", "z3")}
    return dict(files=files, policy="z3", theorem=theorem, facts=facts, **coverage,
                sources={f: sha((source / f).read_bytes()) for f in sources},
                bounds=dict(bounds), measure="x*y", order="nondecreasing",
                **({"sends": dict(PRODUCT_SENDS)} if version >= 9 else {}),
                **({"effects": ("Additional properties for sellX and sellY. " if version >= 11 else "") +
                    "Ordered token transitions and logs under Calls.Ready and Calls.Covered."}
                   if version >= 10 else {}),
                scope="Supported direct histories after successful creation. Bounds concern successful calls only.",
                tokens="Constructor targets require the certified ERC20 code and token state and key premises.",
                availability="Success of external calls and cumulative user outcomes are not guaranteed.")


def liquidity_pools(version):
    """The pinned profile determines which pool certificates are mandatory."""
    return tuple(name for first, name in ((21, "LiquidityMarket"), (22, "PoolShares")) if version >= first)


def check_liquidity(root, source, cases, name, indexed=None):
    import liquidity_bundle
    market = cases.get(name)
    if not isinstance(market, dict):
        raise ValueError(f"missing {name} certificate")
    if indexed is not None and market.get("files") != indexed:
        raise ValueError(f"invalid {name} inventory")
    expected = liquidity_bundle.record(root, source, name)
    if json.dumps(market, sort_keys=True) != json.dumps(expected, sort_keys=True):
        raise ValueError(f"mismatched {name} claims, dependencies or bytecode")


def share_pool_record(package, source, *, callbacks=False):
    """Check the scoped history statement and its inputs as data before Lean replay."""
    import fixed_views
    import fixed_pair_certificate
    import liquidity_bundle as pools

    paths = [package / f for f in pools.PACKAGE]
    if (package.is_symlink() or not package.is_dir() or set(package.iterdir()) != set(paths)
            or any(p.is_symlink() or not p.is_file() for p in paths)):
        raise ValueError("Unexpected SharePool package layout")
    # Same ordered external calls and economic parameters as PoolShares.
    # Transferable internal shares add four ABI entries and two indexed events.
    local = pools.Pool("PoolShares")
    abi = pools._abi(local)
    addr, word = dict(name="", type="address"), dict(name="", type="uint256")
    abi[3:3] = [
        dict(type="function", name=name, inputs=inputs, stateMutability="view" if view else "nonpayable",
             outputs=[word if view else dict(name="", type="bool")])
        for name, inputs, view in (("allowance", [addr, addr], True), ("transfer", [addr, word], False),
                                   ("approve", [addr, word], False), ("transferFrom", [addr, addr, word], False))]
    abi.extend(dict(type="event", name=name, anonymous=False,
                    inputs=[dict(addr, indexed=True)] * 2 + [dict(word, indexed=False)])
               for name in ("Transfer", "Approval"))
    conditions = pools._conditions(local) | fixed_pair_certificate.assumptions(True, callbacks=callbacks)
    for filename, data in (("abi.json", abi), ("assumptions.json", conditions)):
        if (package / filename).read_bytes() != (json.dumps(data, sort_keys=True, indent=2) + "\n").encode():
            raise ValueError(f"Unexpected SharePool {filename}")

    # Bind both claims to the same deployment, methods, images and exact constructor mode.
    path = source / SHARE_POOL_SOURCE
    boot, code = (fixed_views._image(package, name) for name in ("creation", "runtime"))
    if not code or len(boot) <= len(code) or not boot.endswith(code):
        raise ValueError("Mismatched SharePool creation and runtime")
    expected, request = fixed_pair_certificate.obligations(
        fixed_views.prelude(path), "SharePool", boot, code, callbacks=callbacks)
    if callbacks and (conditions.get("callbacks") != "PairHistory.Callbacks"
                      or "Batch.PairHistory.Callbacks " not in expected):
        raise ValueError("Missing SharePool client callback guarantee")
    for name, data in (("Expected.lean", expected), ("Request.lean", request),
                       ("creation.hex", boot.hex() + "\n"), ("runtime.hex", code.hex() + "\n")):
        if (package / name).read_bytes() != data.encode():
            raise ValueError(f"Unexpected SharePool {name}")
    certificate = (package / "Certificate.lean").read_text().splitlines()
    for field, kind, value in (("boot", "Bytes", list(boot)), ("code", "Bytes", list(code)),
                               ("pairReadIds", "List Nat", [2]), ("pairWriteIds", "List Nat", [4, 5])):
        if [s for s in certificate if s.startswith(f"def {field} ")] != [f"def {field} : {kind} := {value}"]:
            raise ValueError(f"Unexpected SharePool {field}")

    trust = package / "trust.json"
    names = token_dependencies(trust)
    report = json.loads(trust.read_bytes())
    tags = ["destinations", "entries", "entries", "entries", "pairQueries", "selector0", "wired"]
    if (set(report) != {"policy", "theorem", "standard", "additional"} or len(set(names)) != len(tags)
            or [n.partition("._native.native_decide.")[0] for n in names]
               != ["FormalEVM.FixedRequest." + tag for tag in tags]
            or any(not re.search(r"\._native\.native_decide\.ax_\d+_\d+$", n) for n in names)
            or any(set(r) != {"name", "claim", "provider"} or not isinstance(r["claim"], str)
                   for r in report["additional"])):
        raise ValueError("Unexpected SharePool native dependencies")
    # Keep the pair reader among the actual native decisions. Full replay checks
    # the jump targets, router and traces without fixing the optimizer's layout.
    claim = " ".join(report["additional"][tags.index("pairQueries")]["claim"].split())
    if not (claim.startswith("decide (FormalEVM.IR.Auto.FrameProof.verifyHeaders "
                             "FormalEVM.IR.Auto.Batch.Accounts.PairRead.check FormalEVM.FixedRequest.code "
                             "FormalEVM.FixedRequest.router ")
            and claim.endswith("(FormalEVM.IR.Auto.FrameProof.pick SharePool.methods FormalEVM.FixedRequest.pairReadIds) "
                               "(FormalEVM.IR.Auto.FrameProof.pick FormalEVM.FixedRequest.tags FormalEVM.FixedRequest.pairReadIds) "
                               "FormalEVM.FixedRequest.pairPaths = true) = true")):
        raise ValueError("Mismatched SharePool pair reader claim")
    return dict(format=1, source=SHARE_POOL_SOURCE, sourceSHA256=sha(path.read_bytes()),
                files={p.name: sha(p.read_bytes()) for p in paths}, facts={"native_decide": len(names)},
                history=conditions["totality"], requires=conditions["requires"], profile=conditions["profile"],
                **({"callbacks": conditions["callbacks"]} if callbacks else {}),
                assumptions=["Successful creation, a non-precompile client and direct client calls.",
                             *conditions["pairScope"].values(),
                             "Coverage.SupportedSeries for external ABI calls. Token behavior and funding "
                             "are not certified by this package."])


def share_pool_format(pinned):
    """Select the extension from the requested Git revision, never the archive."""
    version = pinned.get("SHARE_POOL_FORMAT", 0)
    if type(version) is not int or version not in (0, *SHARE_POOL_SCOPES):
        raise ValueError("Unsupported SharePool format")
    return version


def share_pool_artifact(folder, source, version):
    if version == 1:
        return share_pool_record(folder, source)
    if version in (2, 3):
        import share_pool_bundle
        return share_pool_bundle.record(folder, source, version=version)
    raise ValueError("Unsupported SharePool format")


def build_share_pool(source, folder, version=SHARE_POOL_FORMAT):
    if version not in SHARE_POOL_SCOPES:
        raise ValueError("Unsupported SharePool format")
    command = "build" if version == 1 else "certify"
    flags = [] if version == 1 else ["--optimize", "--rules", SHARE_POOL_RULES, "--pair-scope", SHARE_POOL_REQUESTS]
    controls = [] if version == 1 else ["--linked"]
    subprocess.run([sys.executable, "-B", "scripts/fem.py", command, SHARE_POOL_SOURCE, folder,
                    "--engine", "fixed", "--trust", "native", *flags, "--expected-calls", "100"],
                   cwd=source, check=True)
    subprocess.run([sys.executable, "-B", "scripts/test_release_share_pool.py", folder, *controls],
                   cwd=source, check=True)
    return share_pool_artifact(folder, source, version)


def market_project_format(pinned, source):
    """Older revisions may already have the example but no release extension."""
    version = pinned.get("MARKET_PROJECT_FORMAT", 0)
    if type(version) is not int or version not in (0, *MARKET_PROJECT_SOURCES):
        raise ValueError("Unsupported market project format")
    if not version or (source / MARKET_PROJECT_SOURCES[version]).is_file():
        return version
    if version == 1:  # The original extension was optional if the example was absent.
        return 0
    raise ValueError("Missing MarketReplay source")


def market_project_inputs(source, version):
    spec = source / MARKET_PROJECT_SOURCES[version]
    names = dict(client="LiquidityMarket.lean", providers="Token.lean", rules="LiquidityMarket.peers.rules")
    extra = []
    if version == 1:
        names["peerScope"] = "LiquidityInterleave.scope.json"
    expected = dict(names)
    if version >= 2:
        # The first workload steers compilation. The holdout is replayed only.
        base = "bench/results/project_market"
        paths = ("history.jsonl", "guided/gas.tsv", "holdout/history.jsonl", "holdout/gas.tsv")
        extra = [source / base / path for path in paths]
        history, gas, holdout, fees = (f"../../{base}/{path}" for path in paths)
        expected["history"] = dict(file=history, clientRole="market", optimize=True, replay=[
            dict(gas=gas, column="MarketGuided"), dict(file=holdout, gas=fees, column="MarketGuided")])
    inputs = [spec, *(spec.parent / name for name in names.values()), *extra]
    if any(p.is_symlink() or not p.is_file() for p in inputs):
        raise ValueError(f"Missing {spec.stem} inputs")
    config = json.loads(spec.read_bytes())
    if (not isinstance(config, dict) or config.keys() != {*expected, "optimization"}
            or any(config[k] != value for k, value in expected.items())):
        raise ValueError(f"Unexpected {spec.stem} inputs")
    return inputs


def market_network(plan):
    """Reconstruct the public network obligations from the pinned roles and both histories."""
    import fixed_project_replay as replay

    names = ["ClientDSL.LiquidityMarket", "Provider1DSL.Token"]
    inputs = [
        "init0 image0 p0 _root_.ClientDSL.LiquidityMarket.init Client.slots Client.pairBase\n"
        "      inv0 r0 Client.events _root_.ClientDSL.LiquidityMarket.methods gs0 rd0 wr0",
        "init1 image1 p1 _root_.Provider1DSL.Token.init Provider1.slots Provider1.pairBase\n"
        "      Provider1.condition r1 Provider1.events _root_.Provider1DSL.Token.methods gs1 rd1 wr1",
    ]
    settings = (inputs, {1: " false"}, "Client.paired", "native_decide")
    definition, check, family, _ = replay.family(plan.indices, *settings, "_root_." + names[0])
    yield "deployments", definition, family, check
    for i, row in enumerate(plan.history.replays):
        claim, checks, _ = row.network(i, plan.rules.tokens, plan.indices, *settings, names)
        yield f"network trace{i}", "", claim, checks


def market_replay_history(folder, plan, proof, delivery, facts, version):
    """Bind both concrete traces to the public statement and the native audit."""
    import fixed_project_history

    history = plan.history
    if not plan.guided or plan.requests or len(history.replays) != 2:
        raise ValueError("Unexpected MarketReplay history profile")
    for i, replay in enumerate(history.replays):
        definition, claim, theorem, _ = replay.render(
            i, plan.rules.tokens, plan.indices, "_root_.ClientDSL.LiquidityMarket", "native_decide")
        if definition not in proof or claim not in delivery or theorem not in proof:
            raise ValueError(f"Missing or mismatched MarketReplay trace{i}")
    if ("def observed1 : List PairScope.Request := ProjectReplay.requests trace0 1 ++ "
            "ProjectReplay.requests trace1 1\n" not in proof or
            "Batch.PairScope.Contains _root_.Provider1DSL.Token.methods rd1 wr1 peerInputs observed1" not in delivery):
        raise ValueError("MarketReplay peer scope does not cover both traces")

    tags = {
        "Client": "certified destinations entries entries entries selector0 wired",
        "PairLink": ("leaf1 matches0 matches1 matches2 observedScope1 scope1 supplied "
                     "trace0Checked trace1Checked"),
        "Provider1": "destinations entries entries entries pairQueries wired",
    }
    if version >= 3:
        for name, definition, claim, checks in market_network(plan):
            if definition not in proof or claim not in delivery or checks not in proof:
                raise ValueError(f"Missing or mismatched MarketReplay {name}")
        tags["PairLink"] = ("clearImage1 leaf1 matches0 matches1 matches2 observedScope1 scope1 supplied "
                            "supportedImages trace0Checked trace0Executed trace0Ready trace0Start0 trace0Start1 "
                            "trace0Start2 trace1Checked trace1Executed trace1Ready trace1Start0 trace1Start1 trace1Start2")
    expected = [f"FormalEVM.{ns}.{tag}" for ns, names in tags.items() for tag in names.split()]
    if (len(set(facts)) != len(facts) or len(facts) != len(expected)
            or any(not re.fullmatch(re.escape(tag) + r"\._native\.native_decide\.ax(?:_\d+)+", name)
                   for tag, name in zip(expected, facts))):
        raise ValueError("Unexpected MarketReplay native trust dependencies")

    # The two wired selector lists are in DSL declaration order, as are ABI
    # functions. Recompute the forecasts from the first trace, never the holdout.
    report = history.report()
    forecasts = report["forecasts"] = {}
    selectors = re.findall(r"^def tags : List Nat := (\[.*\])$", proof, re.MULTILINE)
    for i, (key, row) in enumerate(zip(("client", "provider1"), selectors, strict=True)):
        abi = json.loads((folder / key / "abi.json").read_bytes())
        if not isinstance(abi, list) or not all(isinstance(method, dict) for method in abi):
            raise ValueError(f"Invalid MarketReplay {key} ABI")
        names = [method.get("name") for method in abi if method.get("type") == "function"]
        tags = json.loads(row)
        if (not names or not all(isinstance(name, str) and name for name in names)
                or not all(type(tag) is int and 0 <= tag < 2**32 for tag in tags)
                or len(set(tags)) != len(tags) or len(set(names)) != len(names)):
            raise ValueError(f"Invalid MarketReplay {key} methods")
        methods = {name: (tag, None, None) for name, tag in zip(names, tags, strict=True)}
        copies = plan.indices.count(i) if i else 1
        forecasts[key] = fixed_project_history.forecast(history.requests[i], copies, methods)
    return report


def project_settlement(folder, plan, proof):
    """Pin the public statement for a scoped project with one token image.

    Recreate Expected from the inputs and image data. The missing per-image
    proofs affect only imports and per-image evidence. Check the linking
    evidence and final theorem as well. No package code runs here. The Git
    rebuild separately checks all proofs.
    """
    import fixed_pair_link

    items = []
    for path, key in zip(plan.paths, ("client", "provider1"), strict=True):
        files = {name: (folder / key / name).read_text() for name in
                 ("creation.hex", "runtime.hex", "abi.json", "assumptions.json")}
        items.append((path.read_text(), path.stem, files | {"Certificate.lean": "import Expected\n"}))
    _, expected, evidence, binding, _ = fixed_pair_link.assemble(
        items, plan.rules.tokens, plan.indices, "native", [], rules=plan.rules, observed=plan.history,
        requests=plan.requests, peer_requests=plan.peer_requests)
    marker = "namespace ClientDSL\n"
    imports, found, statement = proof.partition(marker)
    _, expected_marker, required = expected.partition(marker)
    _, header, link = evidence.partition(fixed_pair_link.PROOF_HEAD)
    if (not found or not expected_marker or not statement.startswith(required)
            or any(not re.fullmatch(r"import \w+(?:\.\w+)*", line) for line in imports.splitlines())
            or not header or statement.count(header) != 1 or not statement.endswith(header + link + binding)):
        raise ValueError("Mismatched project statement or GeneralSettlement evidence")

    # Require both scoped and general claims in the two fixtures. For LP
    # inventories held by a third token, require its stock and all three legs.
    external = len(plan.rules.tokens) == 3
    totals = {"Complete": 1, "History": 2 if external else 5}
    if external:
        totals.update(CheckedStock=1, TripleHistory=3)
    counts = {f"Batch.Asset.{mode}{name}": n for name, n in totals.items() for mode in ("", "Mixed")}
    before, _, delivery = required.partition("def Delivery : Prop :=\n")
    providers, _, body = before.partition("def GeneralSettlement ")
    reference = "    GeneralSettlement p0 rd0 wr0 Provider1.condition r1 gs1 rd1 wr1"
    if (delivery.splitlines().count(reference) != 1 or "Inputs" in body
            or "Asset.provider init1 image1 " not in providers or "Asset.mixedProvider init1 image1 " not in providers):
        raise ValueError("Missing general settlement obligations")
    # A valid general claim must specialize to the same outcome on the same
    # methods and roles. Remove only the differences in provider and key scope.
    general = body.replace("1General ", "1 ").replace("safe1", "Provider1.condition")
    scoped = delivery.replace("(.scoped clientInputs)", ".manual")

    def clauses(text):
        result = {tag: [] for tag in counts}
        for line in text.splitlines():
            tag = line.lstrip().partition(" ")[0]
            if tag in result:
                result[tag].append(line.strip().removesuffix(" ∧"))
        return result

    claims = clauses(general)
    if claims != clauses(scoped) or any(len(claims[tag]) != n for tag, n in counts.items()):
        raise ValueError("Mismatched scoped and GeneralSettlement obligations")
    return {"GeneralSettlement": 1, **{"GeneralSettlement." + tag: n for tag, n in counts.items()}}


def market_project_record(folder, source, version=MARKET_PROJECT_FORMAT):
    """Check the project as data. The independent rebuild replays the joint proof."""
    import fixed_pair_scope
    import fixed_project
    import liquidity_bundle

    inputs = market_project_inputs(source, version)
    spec = inputs[0]
    plan = fixed_project.read(spec)
    pool = liquidity_bundle.Pool("LiquidityMarket")
    methods = (("seed", "seed"), *liquidity_bundle.LIQUIDITY)
    liquidity = tuple((side, method, *pool.tokens, "supply") for side, method in methods)
    if (plan.roles != dict.fromkeys(pool.tokens, "provider1") or plan.rules.distinct != pool.pairs
            or plan.rules.products != MARKET_PRODUCTS or plan.rules.liquidity != liquidity
            or not plan.peer_requests or plan.profiles.get("providers", {}).get("guarded") is not False):
        raise ValueError(f"Unexpected {spec.stem} rules or scope")

    layout = {"project.json", "Linked.lean", "Linked.lean.trust.json"}
    keys = ("client", "provider1")
    layout.update(f"{k}/{name}" for k in keys
                  for name in ("creation.hex", "runtime.hex", "abi.json", "assumptions.json"))
    if (folder.is_symlink() or any(p.is_symlink() for p in folder.rglob("*"))
            or set(files := inventory(folder)) != layout):
        raise ValueError(f"Unexpected {spec.stem} file inventory")
    proof = (folder / "Linked.lean").read_text()
    facts = token_dependencies(folder / "Linked.lean.trust.json", files["Linked.lean"])
    requests = fixed_pair_scope.literals(plan.peer_requests)
    if f"def peerInputs : List PairScope.Request := [\n  {requests}]\n" not in proof:
        raise ValueError(f"{spec.stem} proof differs from the peer scope")
    obligations = {"Batch.Asset.MixedComplete": 1, "Batch.Asset.MixedCheckedStock": 1,
                   "Batch.Asset.MixedHistory": 2, "Batch.Asset.MixedTripleHistory": 3,
                   "Batch.PairScope.VisitScope": 1}
    delivery, found, _ = proof.partition("def Delivery : Prop :=\n")[2].partition(
        "theorem delivered : Delivery := PairLink.verified")
    if version >= 2:
        # Exclude the proof section. Each claim occurs there again as a theorem.
        delivery = delivery.partition("#eval IO.println")[0]
        obligations.update({"Batch.ProjectReplay.binds": 2, "Batch.ProjectReplay.firstDivergence": 2,
                            "Batch.PairScope.Contains": 1})
    if version >= 3:
        obligations.update({"Batch.ProjectReplay.ProjectSymbolic.Family": 1,
                            "Batch.ProjectReplay.ProjectNetwork.Certified": 2,
                            "Batch.ProjectReplay.ProjectNetwork.Replayed": 2})
    if not found or any(delivery.count(tag + " ") != count for tag, count in obligations.items()):
        raise ValueError(f"Missing {spec.stem} history, stock or scope obligations")

    images = {}
    for i, (key, path) in enumerate(zip(keys, plan.paths, strict=True)):
        image = images[key] = dict(contract=path.stem, sourceSHA256=sha(path.read_bytes()))
        for part, literal in (("creation", "init"), ("runtime", "image")):
            code = bytes.fromhex((folder / key / (part + ".hex")).read_text())
            if not code or f"def {literal}{i} : Bytes := {list(code)}\n" not in proof:
                raise ValueError(f"{spec.stem} proof differs from {key} {part}")
            image[part] = dict(bytes=len(code), sha256=sha(code))
    info = dict(trust="native", images=images, roles=plan.roles, distinct=plan.rules.distinct,
                product=plan.rules.products, liquidity=plan.rules.liquidity, compilerOptions=plan.profiles,
                clientScopeRequests=0, peerScopeRequests=len(plan.peer_requests))
    if version >= 2:
        info["history"] = market_replay_history(folder, plan, proof, delivery, facts, version)
    if version >= 4:
        obligations.update(project_settlement(folder, plan, proof))
    metadata = (folder / "project.json").read_bytes()
    if metadata != (json.dumps(info, indent=2, sort_keys=True) + "\n").encode():
        raise ValueError(f"Mismatched {spec.stem} project metadata")
    return dict(format=version, source=MARKET_PROJECT_SOURCES[version], files=files,
                inputs={p.relative_to(source).as_posix(): sha(p.read_bytes()) for p in inputs},
                project=json.loads(metadata), facts={"native_decide": len(facts)},
                obligations=obligations, theorem="FormalEVM.Request.delivered",
                assumptions=[
                    "Successful creation, distinct addresses outside precompiles with the verified images.",
                    "Represented initial token states and separated allowance keys covering all accesses.",
                    "Direct calls outside the pool must make no external calls.",
                    "Payments are conditional on success. Calls can revert. No gas sufficiency claim.",
                ] + (["Exact receipts and gas apply only to the two recorded histories, including deployments."]
                     if version >= 2 else []) + ([
                    "Fresh deployments use external creators, provider order and matching DSL targets.",
                    "Future journals require admission and role-specific key separation.",
                ] if version >= 3 else []))


def build_market_project(source, folder, version=MARKET_PROJECT_FORMAT):
    subprocess.run([sys.executable, "-B", "scripts/fem.py", "build", MARKET_PROJECT_SOURCES[version], folder,
                    "--engine", "project", "--trust", "native"], cwd=source, check=True)
    return market_project_record(folder, source, version)


def build_artifacts(source, revision, *, linked=False, trusted=False, compiler_only=False):
    target = source / "artifacts"
    if compiler_only:
        if linked or not trusted:
            raise ValueError("compiler-only requires trusted and excludes linked")
        # Older --revision targets predate the standalone compiler controls.
        # Full builds already run the extended version through check.py --bundle.
        controls = "scripts/compiler_regressions.py"
        if (source / controls).is_file():
            subprocess.run([sys.executable, "-B", controls], cwd=source, check=True)
        target.mkdir()
        manifest = {"commit": revision, "toolchain": (source / "lean-toolchain").read_text().strip(),
                    "compilerOnly": True, "scope": "Scalar compiler certificate suite"}
    else:
        evidence = verify_source(source, linked=linked)
        export(source, target, revision, evidence, linked=linked)
        manifest = json.loads((target / "manifest.json").read_bytes())
    if trusted:
        subprocess.run([sys.executable, "-B", "-u", "scripts/trust_suite.py", target / "Trusted"],
                       cwd=source, check=True)
        path = "Trusted/manifest.json"
        checks = (target / path).read_bytes()
        manifest["trusted"] = {"checks": path, "sha256": sha(checks)}
        # Older --revision targets build their own unversioned trust suite.
        payload = json.loads(checks)
        if "format" in payload:
            version = payload["format"]
            if (type(version) is not int or version not in (2, *FIXED_BY_VERSION)
                    or "CertifiedPeer" not in payload["composition"]):
                raise ValueError("unexpected trusted compiler suite")
            manifest["trusted"]["format"] = version
            if version >= 3 and set(payload.get("fixed", {})) != FIXED_BY_VERSION[version]:
                raise ValueError("missing Fixed compiler coverage")
            if version >= 4 and "FixedLink" not in payload["composition"]:
                raise ValueError("missing Fixed link coverage")
            if version >= 5 and "FixedAssumed" not in payload["composition"]:
                raise ValueError("missing conditional Fixed bound")
            if version >= 6 and "TokenLink" not in payload["composition"]:
                raise ValueError("missing certified token link")
            if version >= 7 and "Product" not in payload["composition"]:
                raise ValueError("missing Product bounds and linked certificate")
            if version >= 15 and "FixedRoles" not in payload["composition"]:
                raise ValueError("missing mixed provider roles")
            if version >= 16:
                cfg = Market(version)
                market = payload["composition"].get(cfg.name)
                if not isinstance(market, dict) or market.get("history") != "Timed.TokenHistory":
                    raise ValueError(f"missing {cfg.name} token history")
                if version >= 17:
                    if market.get("dialogue") != "Timed.DialogueHistory":
                        raise ValueError(f"missing {cfg.name} dialogue history")
                    if json.dumps(market.get("products"), sort_keys=True) != json.dumps(market_products(), sort_keys=True):
                        raise ValueError(f"missing or mismatched {cfg.name} product histories")
                if cfg.distinct and market.get("distinct") != cfg.separations():
                    raise ValueError(f"missing or mismatched {cfg.name} DeployedApart proof")
                if cfg.sender_on_success and (market.get("senderOnSuccess") != cfg.sender_on_success
                                              or market.get("assumptions") != cfg.assumptions):
                    raise ValueError(f"missing or mismatched {cfg.name} sender guarantee or assumptions")
                if cfg.funded:
                    costs = market.get("frameGas")
                    if (market.get("funding") != FRAME_FUNDING or not isinstance(costs, dict)
                            or set(costs) != set(SWAPS) or any(type(n) is not int or n <= 0 for n in costs.values())):
                        raise ValueError(f"missing or mismatched {cfg.name} frame schedule")
            for name in liquidity_pools(version):
                check_liquidity(target / "Trusted", source, payload["composition"], name)
            if compiler_only:
                manifest["scope"] = COMPILER_SCOPES[version]
                # --revision may target an older compiler-only profile.
                driver = source / "scripts/release.py"
                pinned = runpy.run_path(str(driver)) if driver.is_file() else {}
                extension = share_pool_format(pinned)
                if extension:
                    manifest["sharePool"] = build_share_pool(source, target / "SharePool", extension)
                    manifest["scope"] += SHARE_POOL_SCOPES[extension]
                project = market_project_format(pinned, source)
                if project:
                    name = Path(MARKET_PROJECT_SOURCES[project]).stem
                    manifest["marketProject"] = build_market_project(source, target / name, project)
                    manifest["scope"] += MARKET_PROJECT_SCOPES[project]
        dump(target / "manifest.json", manifest)


def offline_reports(source):
    for report in ("bench/report.py", "bench/report_cell.py", "bench/deferred.py", "bench/accounts.py"):
        if report == "bench/report.py" or (source / report).is_file():
            subprocess.run([sys.executable, report, "--offline", "--artifacts", "artifacts"],
                           cwd=source, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--revision", default="HEAD", help="commit to compile, ignoring local edits")
    args = profiles(parser)
    # Only the extracted revision and its pinned toolchain supply modules.
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "ELAN_TOOLCHAIN", "PYTHONPATH", "PYTHONOPTIMIZE"):
        os.environ.pop(key, None)
    revision = capture(ROOT, "git", "rev-parse", "--verify", "--end-of-options", args.revision+"^{commit}")
    epoch = capture(ROOT, "git", "show", "-s", "--format=%ct", revision)
    name = "formal-evm-" + revision[:12] + ("-linked" if args.linked else "")
    name += ("-trusted" if args.trusted else "") + ("-compiler" if args.compiler_only else "")
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as folder:
        tmp = Path(folder)
        source = tmp / name
        source.mkdir()
        print("Checking", revision, flush=True)
        subprocess.run(["git", "archive", "-o", tmp / "src.tar", revision], cwd=ROOT, check=True)
        subprocess.run(["tar", "-xf", tmp / "src.tar", "-C", source], check=True)
        original = inventory(source)
        with bench_tools(source, compiler_only=args.compiler_only):
            build_artifacts(source, revision, linked=args.linked, trusted=args.trusted,
                            compiler_only=args.compiler_only)
        files = inventory(source)
        if {k: v for k, v in files.items() if not k.startswith("artifacts/")} != original:
            raise SystemExit("Source files changed during verification")
        (source / "SHA256SUMS").write_text("".join(f"{v}  {k}\n" for k, v in files.items()))
        archive = tmp / (name + ".tar.gz")
        subprocess.run(["tar", "--sort=name", "--owner=0", "--group=0", "--numeric-owner",
                        "--mode=u+rwX,go+rX,go-w", "--mtime=@" + epoch, "--exclude=.lake", "--exclude=.work",
                        "--exclude=__pycache__", "-czf", archive, name], cwd=tmp, check=True)
        # Inspect the on-disk package, including the copied artifacts.
        unpacked = tmp / "unpacked"
        unpacked.mkdir()
        subprocess.run(["tar", "-xzf", archive, "-C", unpacked], check=True)
        subprocess.run(["sha256sum", "-c", "--quiet", "SHA256SUMS"], cwd=unpacked / name, check=True)
        if not args.compiler_only:
            offline_reports(unpacked / name)
        dist = WORK / "releases"
        dist.mkdir(exist_ok=True)
        result = dist / archive.name
        digest = sha(archive.read_bytes())
        if result.exists() and sha(result.read_bytes()) != digest:
            raise SystemExit("Existing release differs for this commit")
        archive.replace(result)
        result.with_suffix(".gz.sha256").write_text(digest + "  " + result.name + "\n")
        print(result, digest)


if __name__ == "__main__":
    main()

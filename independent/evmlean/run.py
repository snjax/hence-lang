"""Build the optional, pinned EVMLean bridge without touching the root lakefile."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from prove import proofs
from tokenproof import pool_proofs, proofs as token_proofs

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
EXTERNAL = ROOT / ".work/evmlean"
REVISION = "771bd5bfa1043f8bfec69bba2f6f4c71e12fdcc0"
REPOSITORY = "https://github.com/lefterislazar/EVMLean.git"
LOCAL = ["Hence/EVM/" + name for name in ("Bytes", "Machine", "Replay", "Path", "Wide")]
LOCAL.append("Hence/Stable/Code")
BRIDGE = ["Word", "Frame", "Step", "Block", "Stable", "Encoding", "Pure", "Inputs",
          "Branches", "Output", "Copy", "Table", "Transport", "Span"]
CALL = ["Static", "StaticStep", "StaticMemory", "StaticWorld", "ClientSpan", "ClientGate",
        "ClientMemory", "ClientPrefix", "ClientSuffix", "Client", "ClientFrame"]
TOKEN = ["Slots", "Effects", "StorageStep", "Stateful", "Control", "Memories", "MemoryStep",
         "Terminal", "Logs", "HashStep", "Lanes", "Columns", "Rotation", "Round", "Permute",
         "Absorb", "Digest", "Hash", "Scan"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ROOTS = {"aligned", "Block.path", "Block.transfer", "stableProduct", "Pure.Equivalent.certifies"}
ENV = dict(os.environ)
ENV.pop("LEAN_PATH", None)
ENV.setdefault("LEAN_NUM_THREADS", "2")


def run(*args, cwd=EXTERNAL, capture=False, env=ENV):
    result = subprocess.run(args, cwd=cwd, env=env, text=True, check=True,
                            stdout=subprocess.PIPE if capture else None)
    if capture:
        return result.stdout.strip()


def checkout(path, url, revision):
    if not (path / ".git").exists():
        path.mkdir(parents=True, exist_ok=True)
        if any(path.iterdir()):
            raise SystemExit(f"expected empty checkout at {path}")
        run("git", "init", "-q", cwd=path)
        run("git", "remote", "add", "origin", url, cwd=path)
        run("git", "fetch", "--depth=1", "origin", revision, cwd=path)
        run("git", "checkout", "--detach", revision, cwd=path)
    actual = run("git", "rev-parse", "HEAD", cwd=path, capture=True)
    if actual != revision or run("git", "status", "--porcelain", cwd=path, capture=True):
        raise SystemExit(f"expected clean checkout of {revision} at {path}")


def prepare():
    checkout(EXTERNAL, REPOSITORY, REVISION)
    manifest = json.loads((EXTERNAL / "lake-manifest.json").read_text())
    mathlib = next(pkg for pkg in manifest["packages"] if pkg["name"] == "mathlib")
    checkout(EXTERNAL / ".lake/packages/mathlib", mathlib["url"], mathlib["rev"])
    if not (EXTERNAL / ".lake/build/lib/lean/Ethereum/Theory/OpcodeLemmas.olean").exists():
        modules = {m for p in (EXTERNAL / "Ethereum").rglob("*.lean")
                   for m in re.findall(r"^import (Mathlib\.[\w.]+)", p.read_text(), re.M)}
        run("lake", "exe", "cache", "get", *sorted(modules))
    run("lake", "--log-level=error", "build", "Ethereum.Theory.OpcodeLemmas", "Ethereum.RLPDecode")
    paths = run("lake", "env", "printenv", "LEAN_PATH", capture=True)
    return [str((EXTERNAL / p).resolve()) for p in paths.split(os.pathsep)]


def check_report(text, expected):
    print(text, flush=True)
    seen = set()
    for name, ax in re.findall(r"'Hence\.Bridge\.([\w.]+)' depends on axioms: \[([^\]]*)\]", text):
        seen.add(name)
        extra = set(ax.split(", ")) - ALLOWED
        if extra:
            raise SystemExit(f"unexpected axioms for {name}: {extra}")
    if seen != expected:
        raise SystemExit(f"unexpected roots {seen}")


def inputs(dirs, packages):
    if not dirs and not packages:
        fixtures = json.loads((HERE / "examples.json").read_text())
        for name, pair in fixtures.items():
            yield name, {key: bytes.fromhex(value) for key, value in pair.items()}, None
    for path in [*dirs, *packages]:
        pair = {key: bytes.fromhex((path / (key + ".hex")).read_text())
                for key in ("runtime", "creation")}
        name, spec = path.name, None
        if path in packages:
            spec = (path / "Certificate.lean").read_text()
            m = re.search(r"^theorem certified : (?:Binary|Certified) Examples\.([A-Z]\w*) ",
                          spec, re.M)
            if not m:
                raise SystemExit(f"expected Binary or LibraryABI certificate in {path}")
            name = m.group(1)
        yield name, pair, spec


def link(name, spec):
    cert = f"Hence.Certificates.{name}"
    if "theorem certified : Binary " in spec:
        kind, args, proof = "Single", "", ""
    else:
        m = re.search(r"run init i gas = \(boot rt (\d+) i\).settle gas", spec)
        if not m:
            raise SystemExit(f"missing constructor invoice for {name}")
        kind, args, proof = "Multiple", " " + m.group(1), f" {cert}.creation"
    imports, composition = "", ""
    if kind == "Multiple":
        imports = "import ClientFrame\n"
        composition = f"""
theorem staticcall : Static.Coupled {cert}.certified :=
  Static.coupled {cert}.certified linked.call

theorem client : Client.Certified {cert}.certified :=
  Client.certified {cert}.certified linked.call

theorem frameReceipt : Client.Public {cert}.certified :=
  Client.publicFrames {cert}.certified linked.call
"""
    return kind, f"""{imports}import {kind}
import DSL{name}
import Bytes{name}
namespace Hence.Bridge.Pure.{name}

theorem linked : {kind} {cert}.certified{args} :=
  {kind.lower()} {cert}.certified{proof} Constructor.runtime runtime

theorem classified : {kind}Classified {cert}.certified := linked.classified
{composition}
end Hence.Bridge.Pure.{name}
"""


def verify(path, paths, dirs, packages, token=False):
    toolchain = (EXTERNAL / "lean-toolchain").read_text().strip()
    # `lean +VERSION` downloads a missing version without asking.
    if toolchain not in subprocess.run(["elan", "toolchain", "list"], capture_output=True, text=True, check=True).stdout.split():
        raise SystemExit(f"This check uses another Lean version. Install it first: elan toolchain install {toolchain}")
    lean = ["lean", "+" + toolchain]
    env = {**ENV, "LEAN_PATH": os.pathsep.join([str(path), *paths])}

    built = set()

    def build(module, text):
        if module in built:
            return
        for parent in re.findall(r"^import (Hence\.[\w.]+)", text, re.M):
            if parent not in built:
                build(parent, (ROOT / (parent.replace(".", "/") + ".lean")).read_text())
        built.add(module)
        print(f"Checking {module}", flush=True)
        source = Path(module.replace(".", "/") + ".lean")
        (path / source).parent.mkdir(exist_ok=True, parents=True)
        (path / source).write_text(text)
        return run(*lean, "-s", "65536", "-DElab.async=false", "-o",
                   source.with_suffix(".olean"), source, cwd=path,
                   capture=(module == "Audit"), env=env)

    for module in [*LOCAL, *BRIDGE]:
        origin = ROOT if module in LOCAL else HERE
        build(module.replace("/", "."), (origin / (module + ".lean")).read_text())
    roots = set(ROOTS)
    generated = []
    if token:
        for module in TOKEN:
            build(module, (HERE / (module + ".lean")).read_text())
        for part in ("runtime", "creation"):
            file = ROOT / "backend" / f"token.{part}.hex"
            raw = bytes.fromhex(file.read_text().strip().removeprefix("0x"))
            print(f"Token {part} ({len(raw)} bytes) sha256 {hashlib.sha256(raw).hexdigest()}",
                  flush=True)
        build("TokenBytes", token_proofs(ROOT / "backend"))
        links = ["TokenLink", "TokenLiteral", "TokenState", "TokenCreate", "Static", "StaticStep",
                 "Message", "TokenMessage", "TokenCall", "TokenSite",
                 "TokenCheck", "TokenGate", "TokenAfter", "TokenPass", "TokenPrepare",
                 "TokenIntervals", "TokenResume", "TokenPair", "PoolEntry", "PoolRouter",
                 "PoolDispatch", "StoragePath", "PoolPath", "PoolAddress"]
        for module in links:
            build(module, (HERE / (module + ".lean")).read_text())
        v1 = bytes.fromhex((ROOT / "backend/v1.runtime.hex").read_text().strip().removeprefix("0x"))
        print(f"V1 runtime ({len(v1)} bytes) sha256 {hashlib.sha256(v1).hexdigest()}", flush=True)
        build("PoolBytes", pool_proofs(ROOT / "backend"))
        pool = ["PoolViews", "PoolPricing", "PoolPrepare", "PoolTemp", "PoolFill", "PoolLock",
                "PoolTrace", "PoolRelease", "PoolStores", "PoolSettlement", "PoolSchedule",
                "PoolRun", "PoolComplete", "PoolClosed", "PoolMessage", "PoolAssets", "PoolPayments",
                "PoolModel", "PoolSeed", "PoolSeedResult", "PoolSwap", "PoolSound",
                "PoolBudget", "PoolReserve", "PoolAllowed", "PoolLive", "PoolCap"]
        for module in pool:
            build(module, (HERE / (module + ".lean")).read_text())
        build("V1Literal", f"""import PoolCap
set_option maxRecDepth 4096
theorem Hence.Bridge.ERC20.Pool.literal : Hence.V1.code = {list(v1)} := rfl
""")
        generated.extend([*TOKEN, "TokenBytes", *links, "PoolBytes", *pool, "V1Literal"])
        roots.update({"Keccak.agrees", "Keccak.abi", "Keccak.verified", "Slots.Token.Runtime.equivalent",
                      "Slots.Token.Creation.equivalent", "ERC20.classified", "ERC20.initializes",
                      "ERC20.effective", "ERC20.activate", "Slots.Message.execute",
                      "ERC20.message", "ERC20.call", "ERC20.staticcall", "ERC20.staticBalance",
                      "ERC20.Pool.Ready.gasStep", "ERC20.Pool.Ready.callStep",
                      "ERC20.Pool.Ready.dispatch", "ERC20.Pool.Ready.isolated",
                      "ERC20.Pool.Ready.span", "ERC20.Pool.Ready.entered",
                      "ERC20.Pool.Ready.moves", "ERC20.Pool.Ready.refused",
                      "ERC20.Pool.Check.run", "ERC20.Pool.Ready.validate",
                      "ERC20.Pool.Ready.passes", "ERC20.Pool.Ready.fails",
                      "ERC20.Pool.Ready.accepted", "ERC20.Pool.Ready.rejected",
                      "ERC20.Pool.Link.seed", "ERC20.Pool.Link.trade",
                      "ERC20.Pool.Ready.secondCall", "ERC20.Pool.Ready.pair",
                      "ERC20.Pool.guarded", "ERC20.Pool.blocked", "ERC20.Pool.decoded",
                      "ERC20.Pool.malformed", "ERC20.Pool.dispatch", "ERC20.Pool.views",
                      "ERC20.Pool.seedEntry", "ERC20.Pool.tradeEntry", "ERC20.Pool.Access.protect",
                      "ERC20.Pool.Pair.finish", "ERC20.Pool.Protected.schedule",
                      "ERC20.Pool.seedPacked", "ERC20.Pool.tradePacked",
                      "ERC20.Pool.seedFinish", "ERC20.Pool.tradeFinish",
                      "ERC20.Pool.seedCalls", "ERC20.Pool.tradeCalls",
                      "ERC20.Pool.runSeed", "ERC20.Pool.runTrade", "ERC20.Pool.complete",
                      "ERC20.Pool.Classified.closed", "ERC20.Pool.message",
                      "ERC20.Pool.Ready.paid", "ERC20.Pool.Schedule.succeeds",
                      "ERC20.Pool.readOnly.sound", "ERC20.Pool.seed.sound", "ERC20.Pool.trade.sound",
                      "ERC20.Pool.Classified.sound", "ERC20.Pool.ensemble",
                      "ERC20.Pool.Ready.funded", "ERC20.Pool.Schedule.funded",
                      "ERC20.Pool.Classified.live", "ERC20.Pool.required_le",
                      "ERC20.Pool.progress"})
    pairs = () if token and not dirs and not packages else inputs(dirs, packages)
    for name, pair, spec in pairs:
        module = "Bytes" + name
        if module in generated:
            raise SystemExit(f"duplicate name {name}")
        for key, data in pair.items():
            print(f"{name} {key} ({len(data)} bytes) sha256 {hashlib.sha256(data).hexdigest()}",
                  flush=True)
        build(module, proofs(name, **pair))
        generated.append(module)
        roots.add(f"Pure.{name}.runtime")
        if "creation" in pair:
            roots.add(f"Pure.{name}.Constructor.runtime")
        if spec is not None:
            kind, linked = link(name, spec)
            if kind not in generated:
                build(kind, (HERE / (kind + ".lean")).read_text())
                generated.append(kind)
            if kind == "Multiple":
                for bridge in CALL:
                    if bridge not in generated:
                        build(bridge, (HERE / (bridge + ".lean")).read_text())
                        generated.append(bridge)
                roots.update({f"Pure.{name}.staticcall", f"Pure.{name}.client",
                              f"Pure.{name}.frameReceipt"})
            build("DSL" + name, spec)
            build("Linked" + name, linked)
            generated.extend(["DSL" + name, "Linked" + name])
            roots.add(f"Pure.{name}.linked")
            roots.add(f"Pure.{name}.classified")
    audit = "".join(f"import {m}\n" for m in dict.fromkeys(generated)) + (HERE / "Audit.lean").read_text()
    audit += "".join(f"#print axioms Hence.Bridge.{r}\n" for r in sorted(roots - ROOTS))
    check_report(build("Audit", audit), roots)
    checker = Path(run(*lean, "--print-prefix", cwd=path, capture=True)) / "bin/leanchecker"
    # Keep imports in one process per module. Concurrent olean replays of
    # these large imports can crash the 4.36.0 checker on some systems.
    for module in dict.fromkeys([*BRIDGE, *generated]):
        run(checker, "-v", module, cwd=path, env={**env, "LEAN_NUM_THREADS": "1"})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bytes", type=Path, action="append", default=[],
                        help="directory with runtime.hex and creation.hex (repeatable)")
    parser.add_argument("--package", type=Path, action="append", default=[],
                        help="verify byte pair against Certificate.lean (repeatable)")
    parser.add_argument("--token", action="store_true",
                        help="verify ERC-20 creation, runtime and V1 with two tokens against DSL")
    args = parser.parse_args()
    run(sys.executable, "-B", HERE / "inventory.py", cwd=ROOT)
    deps = prepare()
    with tempfile.TemporaryDirectory(dir=ROOT / ".work", prefix="evmlean-check-") as tmp:
        verify(Path(tmp), deps, args.bytes, args.package, args.token)

"""Directory profiles. A failed delivery check never switches to partial replay."""
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
PROTOCOLS = {
    "market": "Market.Delivery for the reference sources, recorded calls and separated storage",
    "market-slices": "PARTIAL Market.Replay.Certified for equivalent imports and edited actions, storage history from inputs with reached child results, Program.admits for every successful return, no whole-world lifetime theorem",
    "three-pool-linked": "ThreePool.Linked with one LP and three identical coin runtimes, represented states and separated keys",
    "three-pool": "ThreePool reference lifetime, external interfaces assumed, no linked token images",
}


def selected(engine, source):
    import verify_market as market
    if engine in ("three-pool", "three-pool-linked"):
        import verify_three_pool as pool
        if source.is_file() or source.is_symlink():
            return {pool.RATE: pool.bounded(source, 4096)}
        return pool.approved(source)
    files = market.read(source, market.SOURCES)
    if engine == "market":
        for name, data in market.read(ROOT / "examples/historical", market.SOURCES).items():
            if files[name] != data:
                raise ValueError(f"{engine} requires the reference {name}")
    return files


def explain(engine, files):
    import lake_build
    import verify_market as market
    if engine in ("three-pool", "three-pool-linked"):
        import verify_three_pool as pool
        n, d = pool.parse_rate(files[pool.RATE])
        print(f"Internal lpRate(fee) = fee * {n} / {d}")
        if files.keys() == {pool.RATE}:
            files = pool.approved(pool.APPROVED)
        modules = ("FormalEVM.DSL.ThreePool.Contract", "FormalEVM.DSL.Fixed.Json",
                   "FormalEVM.ThreePool.Solvers")
        program = pool.formula_sources(files) + """
open IR.Checked.Loop
def checkUpdate (name : String) (source : List Nat) (reference : Update) : IO Unit := do
  let some key := Update.key source | throw (IO.userError s!"Invalid solver in {name}")
  unless some key = Update.key reference.source do
    throw (IO.userError s!"Different iteration in {name}")
#eval show IO Unit from do
  checkUpdate "Invariant.fem" invSource ThreePool.invUpdate
  checkUpdate "Reserve.fem" reserveSource ThreePool.outUpdate
  IO.println ("ABI " ++ DSL.ThreePool.abi.json.compress)
"""
    else:
        modules = ("FormalEVM.DSL.Exchange.Sources", "FormalEVM.DSL.Service.Json")
        program = market.source_literals(files) + """
#eval show IO Unit from do
  match DSL.Exchange.Full.elaborateSources shares base actions with
  | .ok p => IO.println ("ABI " ++ p.abiJson.compress)
  | .error reason => throw (IO.userError reason)
"""
    lake_build.build(*modules, stdout=subprocess.DEVNULL)
    imports = "".join(f"import {mod}\n" for mod in modules)
    query = imports + "open FormalEVM\nset_option maxRecDepth 160000\n" + program + "\n"
    result = lake_build.run(ROOT, "env", "lean", "--stdin", text=True, input=query, capture_output=True)
    if result.returncode:
        raise ValueError((result.stdout + result.stderr).strip())
    abi, = [json.loads(line[4:]) for line in result.stdout.splitlines() if line.startswith("ABI ")]
    methods = [e["name"] for e in abi if e["type"] == "function"]
    if any(e["type"] == "receive" for e in abi):
        methods.append("receive()")
    print("Methods  " + ", ".join(methods))


def linked_pool(source, folder, create, *, gas=False):
    import verify_three_pool as pool
    names = ("curve_lp.runtime.hex", "token.runtime.hex")
    files = pool.prepare(source, folder, export=create, linked=True, extra=names)
    if create:
        files.update(pool.read(ROOT / "backend", names))
    # The same closed bytes supply both the theorem and the reported code hashes.
    peers = tuple(pool.decode_peer(files[name], name) for name in names)
    files["abi.json"], trust = pool.replay(files, peers=peers, native_images=True)
    lp, coin = [hashlib.sha256(code).hexdigest() for code in peers]
    report = dict(scope="ThreePool.Linked+Lifetime+TotalWithChecks", trust=trust,
                  runtimeSHA256={"lp": lp, "coins": [coin] * 3},
                  sha256={k: hashlib.sha256(v).hexdigest() for k, v in files.items()})
    if gas:
        import three_pool_gas
        # Bind all three images to the exact replay snapshot. Never reopen
        # mutable package files or fall back to default peers for this step.
        with TemporaryDirectory() as tmp:
            paths = [Path(tmp) / name for name in ("runtime.hex", *names)]
            for path in paths:
                path.write_bytes(files[path.name])
            runtime, lp_image, coin_image = paths
            report["gas"] = three_pool_gas.report(runtime=runtime, lp=lp_image, coin=coin_image)
    if create:
        folder.mkdir()
        for name, data in files.items():
            (folder / name).write_bytes(data)
    return report


def replay(engine, source, folder, create, *, gas=False, history=None):
    if engine in ("three-pool", "three-pool-linked"):
        import verify_three_pool as pool
        raw = pool.bounded(source / pool.RATE, 4096)
        n, d = pool.parse_rate(raw)
        # Reuse verified bytes for the same checked operands. Reducing the
        # fraction here would silently change the multiplication boundary.
        # The delivery still proves equality to the unmodified input AST.
        if (n, d) != pool.parse_rate(pool.bounded(pool.APPROVED / pool.RATE, 4096)):
            from pool_workspace import specialize
            return specialize(engine, source, folder, create, gas=gas)
        if not (source / "Contract.lean").exists():
            for name, data in pool.approved(pool.APPROVED).items():
                if name != pool.RATE:
                    (source / name).write_bytes(data)
        report = replay_reference(engine, source, folder, create, gas=gas)
        report["lpRate"] = {"numerator": n, "denominator": d}
        return report
    return replay_reference(engine, source, folder, create, history=history)


def replay_reference(engine, source, folder, create, *, gas=False, history=None):
    if engine == "three-pool-linked":
        return linked_pool(source, folder, create, gas=gas)
    if engine == "market-slices":
        from verify_market_entry import run
        return run(source, folder, export=create, history=history)
    if engine == "market":
        from verify_market import run
        files = run(source, folder, create=create)
        scope = "Market.Delivery"
    else:
        from verify_three_pool import run
        files = run(source, folder, export=create)
        scope = "ThreePool.Lifetime+TotalWithChecks"
    return dict(scope=scope, trust={"policy": "kernel"},
                sha256={k: hashlib.sha256(v).hexdigest() for k, v in files.items()})


def perform(args):
    engine = args.engine
    gas = getattr(args, "gas", False)
    history = getattr(args, "history", None)
    if history is not None:
        if engine != "market-slices":
            raise ValueError("--history requires --engine market-slices")
        from verify_market import bounded
        history = bounded(history, 1000000)
    for name, value in vars(args).items():
        if name not in {"source", "command", "engine", "package", "trust", "gas", "history"} and value is not None and value is not False:
            raise ValueError(f"--{name.replace('_', '-')} is unsupported for {engine}")
    policy = "native" if engine in ("market-slices", "three-pool-linked") else None
    if args.command != "explain" and args.trust != policy:
        if policy:
            raise ValueError(f"{engine} requires --trust native")
        raise ValueError(f"{engine} uses kernel replay only, omit --trust")
    print(f"Profile  {engine} ({PROTOCOLS[engine]})", flush=True)
    print(f"Trust    {policy or 'kernel'}", flush=True)
    files = selected(engine, args.source)
    if args.command == "explain":
        return explain(engine, files)
    target = args.package.absolute()
    create = args.command == "build"
    if target.is_symlink() or (target.exists() if create else not target.is_dir()):
        raise ValueError("Expected a new package directory" if create else "Expected a regular package directory")
    # Freeze the selected source once. Proof replay reads no executable files from the package.
    with TemporaryDirectory() as tmp:
        source = Path(tmp)
        for name, data in files.items():
            (source / name).write_bytes(data)
        if create:
            target.parent.mkdir(parents=True, exist_ok=True)
            with TemporaryDirectory(dir=target.parent) as staging:
                out = Path(staging) / "package"
                report = replay(engine, source, out, True, gas=gas, history=history)
                if target.exists() or target.is_symlink():
                    raise FileExistsError(target)
                out.rename(target)
        else:
            report = replay(engine, source, target, False, gas=gas, history=history)
    print(json.dumps(report, sort_keys=True))

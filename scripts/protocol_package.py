"""Directory profiles. A failed delivery check never switches to partial replay."""
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
PROTOCOLS = {
    "market": "Market.Delivery for the reference sources, recorded calls and separated storage",
    "market-slices": "PARTIAL Market.Replay.Required for edited actions, no lifetime theorem",
    "three-pool": "ThreePool reference lifetime, external interfaces assumed, no linked token images",
}


def selected(engine, source):
    import verify_market as market
    if engine == "three-pool":
        import verify_three_pool as pool
        return pool.approved(source)
    files = market.read(source, market.SOURCES)
    fixed = market.SOURCES if engine == "market" else market.SOURCES[:2]
    for name, data in market.read(ROOT / "examples/historical", fixed).items():
        if files[name] != data:
            raise ValueError(f"{engine} requires the reference {name}")
    return files


def explain(engine, files):
    import lake_build
    import verify_market as market
    if engine == "three-pool":
        modules = ("FormalEVM.DSL.ThreePool.Contract", "FormalEVM.DSL.Fixed.Json")
        program = '#eval IO.println ("ABI " ++ DSL.ThreePool.abi.json.compress)'
    else:
        modules = ("FormalEVM.DSL.Exchange.Actions", "FormalEVM.DSL.Service.Json")
        program = market.literal("actions", "List Nat", files["ExchangeActions.fem"]) + """
#eval show IO Unit from do
  match DSL.Service.parse actions DSL.Exchange.Full.imports with
  | .ok p => IO.println ("ABI " ++ p.abiJson.compress)
  | .error _ => throw (IO.userError "Invalid service")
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


def replay(engine, source, folder, create):
    if engine == "market-slices":
        from verify_market_entry import run
        return run(source, folder, export=create)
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
    for name, value in vars(args).items():
        if name not in {"source", "command", "engine", "package", "trust"} and value is not None and value is not False:
            raise ValueError(f"--{name.replace('_', '-')} is unsupported for {engine}")
    policy = "native" if engine == "market-slices" else None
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
                report = replay(engine, source, out, True)
                if target.exists() or target.is_symlink():
                    raise FileExistsError(target)
                out.rename(target)
        else:
            report = replay(engine, source, target, False)
    print(json.dumps(report, sort_keys=True))

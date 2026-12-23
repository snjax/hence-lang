"""Directory profiles. A failed delivery check never switches to partial replay."""
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
PROTOCOLS = {
    "market-factory": "AtomicFactory with a linked equivalent Market, all CREATE budgets and fresh cold setup",
    "market": "Market.Delivery for the reference model, recorded calls and installed network histories",
    "market-slices": "PARTIAL Market.Replay.Certified for equivalent imports and edited actions, storage history from inputs with reached child results, Program.admits for every successful return, no whole-world lifetime theorem",
    "three-pool-linked": "ThreePool.Linked with one LP and three identical coin runtimes, represented states and separated keys",
    "three-pool": "ThreePool reference lifetime, external interfaces assumed, no linked token images",
}


def selected(engine, source, *, model=False):
    import verify_market as market
    if engine in ("three-pool", "three-pool-linked"):
        import verify_three_pool as pool
        if source.is_file() or source.is_symlink():
            return {pool.RATE: pool.bounded(source, 4096)}
        return pool.selected_sources(source)
    if engine == "market-factory":
        import verify_atomic_factory as factory
        return market.read(source, factory.SOURCES)
    files = market.read(source, market.SOURCES)
    if engine == "market" and not model:
        for name, data in market.read(ROOT / "examples/historical", market.SOURCES).items():
            if files[name] != data:
                raise ValueError(f"{engine} requires the reference {name} in kernel mode. "
                                 "Use --trust native to check equivalent DSL sources.")
    return files


def explain(engine, files):
    import lake_build
    import verify_market as market
    if engine in ("three-pool", "three-pool-linked"):
        import verify_three_pool as pool
        raw = files[pool.RATE]
        public = pool.public_edit(files)
        n, d, terms, (fee, admin, delay, divisor, bias, scale) = pool.parse_config(raw, public)
        print(f"Internal lpRate(fee) = fee * {n} / {d}")
        numerator = f"(amount * rate + {bias})" if bias else "amount * rate"
        print(f"Internal charge(amount, rate) = {numerator} / {divisor}")
        print(f"Internal swapOutput(delta) = {terms[0]}")
        print(f"Reserve multipliers [1, {scale}, {scale}]")
        print(f"Proposals maxFee = {fee}, maxAdminFee = {admin}, adminDelay = {delay} seconds")
        if files.keys() == {pool.RATE}:
            files = pool.approved(pool.APPROVED)
        modules = ("Hence.DSL.ThreePool.Contract", "Hence.DSL.Fixed.Json",
                   "Hence.ThreePool.Solvers")
        program = pool.formula_sources(files) + """
open IR.Checked.Loop
def checkUpdate (name : String) (source : List Nat) (reference : Update) : IO Unit := do
  let some key := Update.key source | throw (IO.userError s!"Invalid solver in {name}")
  unless some key = Update.key reference.source do
    throw (IO.userError s!"Different iteration in {name}")
#eval show IO Unit from do
  checkUpdate "Invariant.hence" invSource ThreePool.invUpdate
  checkUpdate "Reserve.hence" reserveSource ThreePool.outUpdate
  match """ + pool.interface_query(public) + " " + str(list(raw)) + """ with
  | .ok abi => IO.println ("ABI " ++ abi.json.compress)
  | .error reason => throw (IO.userError reason)
"""
    else:
        modules = ("Hence.DSL.Exchange.Sources", "Hence.DSL.Service.Json")
        program = market.source_literals(files) + """
#eval show IO Unit from do
  match DSL.Exchange.Full.elaborateSources shares base actions with
  | .ok p => IO.println ("ABI " ++ p.abiJson.compress)
  | .error reason => throw (IO.userError reason)
"""
        if engine == "market-factory":
            import verify_atomic_factory as factory
            config, _ = factory.schema(files)
        if engine in ("market", "market-factory"):
            modules += ("Hence.DSL.Exchange.Full", "Hence.IR.Auto.ServiceEquiv")
            program += """
#eval show IO Unit from do
  let deps := DSL.Exchange.Full.dependencies shares base
  unless DSL.Service.Equivalence.accepts actions deps DSL.Exchange.Full.program do
    throw (IO.userError "Different Exchange model")
"""
    lake_build.build(*modules, stdout=subprocess.DEVNULL)
    imports = "".join(f"import {mod}\n" for mod in modules)
    query = imports + "open Hence\nset_option maxRecDepth 160000\n" + program + "\n"
    result = lake_build.run(ROOT, "env", "lean", "--stdin", text=True, input=query, capture_output=True)
    if result.returncode:
        raise ValueError((result.stdout + result.stderr).strip())
    abi, = [json.loads(line[4:]) for line in result.stdout.splitlines() if line.startswith("ABI ")]
    if engine == "market-factory":
        print("Factory  " + config["lookup"] + ", " + config["create"])
    methods = [e["name"] for e in abi if e["type"] == "function"]
    if any(e["type"] == "receive" for e in abi):
        methods.append("receive()")
    print("Methods  " + ", ".join(methods))


def snapshot_trace(engine, directory, target, compare):
    """Copy only bounded data. Specialization must see these exact inputs too."""
    from verify_market import bounded
    if directory.is_symlink() or not directory.is_dir():
        raise ValueError("Expected a regular replay directory")
    names = {"history.jsonl": 16_000_000, "gas.tsv": 1_000_000}
    if engine == "three-pool-linked" and ((directory / "inputs.json").exists()
                                         or (directory / "inputs.json").is_symlink()):
        names["inputs.json"] = 100_000
    if engine in ("market", "market-slices"):
        names.update({"inputs.json": 100_000, "registry.runtime.hex": 49155,
                      "registry.creation.hex": 49155})
        if compare:
            if (directory / "v1").is_symlink():
                raise ValueError("Expected a regular v1 replay directory")
            names.update({"v1/" + name: size for name, size in names.items()
                          if not name.startswith("registry.")})
    for name, size in names.items():
        out = target / name
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_bytes(bounded(directory / name, size))
    return target


def require_coverage(value):
    """A specialized verifier must also return the requested complete report."""
    if (not isinstance(value, dict) or type(value.get("required")) is not int or value["required"] <= 0
            or type(value.get("covered")) is not int or value["covered"] != value["required"]
            or value.get("missing") != [] or not isinstance(value.get("targets"), list) or not value["targets"]):
        raise ValueError("Missing or incomplete protocol coverage report")
    return value


def cover_inputs(engine, model, trace, requests):
    if engine == "market":
        if trace is None or not model:
            raise ValueError("--cover requires --trust native --replay DIR for --engine market")
    elif engine == "market-factory":
        if requests is None:
            raise ValueError("--cover requires --requests JSON for --engine market-factory")
    elif engine == "three-pool-linked":
        if trace is None and requests is None:
            raise ValueError("--cover requires --replay DIR or --requests JSON for --engine three-pool-linked")
    else:
        raise ValueError("Protocol --cover requires market, market-factory or three-pool-linked")


def suffix_independence(theorem):
    """Scope of the static ABI conjunct in the verifier's Required statement."""
    return dict(theorem=theorem, requires=["installedRuntime", "knownSelector",
                                          "completeStaticArguments", "equalFrameGas"],
                result="equalFrameExecution", excludes=["intrinsicGas", "receive", "fallback"])


def linked_pool(source, folder, create, *, gas=False, trace=None, requests=None, cover=False):
    import verify_three_pool as pool
    history, requests = pool.scenario(trace, requests)
    names = ("curve_lp.runtime.hex", "token.runtime.hex")
    files = pool.prepare(source, folder, export=create, linked=True, extra=names)
    if create:
        files.update(pool.read(ROOT / "backend", names))
    # The same closed bytes supply both the theorem and the reported code hashes.
    peers = tuple(pool.decode_peer(files[name], name) for name in names)
    pool.check_manifest(trace, history, files, peers)
    if history is not None:
        pool.build_replay()
    files["abi.json"], trust = pool.replay(files, peers=peers, native_images=True, history=history,
                                           requests=requests, cover=cover)
    lp, coin = [hashlib.sha256(code).hexdigest() for code in peers]
    report = dict(scope="ThreePool.Linked+Lifetime+TotalWithChecks", trust=trust,
                  suffixIndependence=suffix_independence("IR.FixedEntry.TailIndependent"),
                  runtimeSHA256={"lp": lp, "coins": [coin] * 3},
                  sha256={k: hashlib.sha256(v).hexdigest() for k, v in files.items()})
    if history is not None:
        report["scenario" if trace is None else "replay"] = pool.replay_report(history, trust, requests)
    if cover:
        report["coverage"] = require_coverage(getattr(history, "coverage", None))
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


def replay(engine, source, folder, create, *, gas=False, history=None, trace=None, compare=False, model=False,
           requests=None, cover=False):
    if cover:
        cover_inputs(engine, model, trace, requests)
    if requests is not None and engine not in ("three-pool-linked", "market-factory"):
        if engine != "market" or not model or trace is None:
            raise ValueError("--requests requires three-pool-linked, market-factory or market with --trust native --replay DIR")
    if engine in ("three-pool", "three-pool-linked"):
        import verify_three_pool as pool
        raw = pool.bounded(source / pool.RATE, 4096)
        # A method moved between Public.hence and ThreePool.hence must
        # never be checked against the unedited method list.
        path = source / pool.PUBLIC
        if path.exists() or path.is_symlink():
            public = pool.public_edit({pool.PUBLIC: pool.bounded(path, 100000)})
            if public is not None:
                from pool_workspace import specialize
                pool.parse_config(raw, public)
                return specialize(engine, source, folder, create, gas=gas, trace=trace,
                                  requests=requests, cover=cover)
        config = pool.parse_config(raw)
        n, d, terms, (fee, admin, delay, divisor, bias, scale) = config
        # Reuse only identical policy, source tokens and operands. Reducing the
        # fraction here would silently change the multiplication boundary.
        # The delivery still proves equality to the unmodified input AST.
        if config != pool.parse_config(pool.bounded(pool.APPROVED / pool.RATE, 4096)):
            from pool_workspace import specialize
            return specialize(engine, source, folder, create, gas=gas, trace=trace, requests=requests, cover=cover)
        if not (source / "Contract.lean").exists():
            for name, data in pool.approved(pool.APPROVED).items():
                if name != pool.RATE:
                    (source / name).write_bytes(data)
        report = replay_reference(engine, source, folder, create, gas=gas, trace=trace, requests=requests, cover=cover)
        report["lpRate"] = {"numerator": n, "denominator": d}
        report["charge"] = dict(denominator=divisor)
        if bias:
            report["charge"]["bias"] = bias
        report["swapOutput"] = terms[0]
        report["reserveMultipliers"] = [1, scale, scale]
        report["proposals"] = dict(maxFee=fee, maxAdminFee=admin, adminDelay=delay)
        return report
    if engine in ("market-slices", "market-factory") or model:
        from market_fee import dispatch
        return dispatch(source, folder, create, engine=engine, history=history, trace=trace, compare=compare,
                        requests=requests, cover=cover)
    return replay_reference(engine, source, folder, create, history=history, trace=trace, compare=compare,
                            model=model, requests=requests, cover=cover)


def replay_reference(engine, source, folder, create, *, gas=False, history=None, trace=None, compare=False,
                     model=False, requests=None, cover=False):
    if engine == "three-pool-linked":
        return linked_pool(source, folder, create, gas=gas, trace=trace, requests=requests, cover=cover)
    if engine == "market-factory":
        import verify_atomic_factory as factory
        return factory.package(source, folder, create, history=history, requests=requests, cover=cover)
    if engine == "market-slices":
        from verify_market_entry import run
        return run(source, folder, export=create, history=history, trace=trace, compare=compare)
    if engine == "market":
        import verify_market as market
        scope = "Market.ModelDelivery" if model else "Market.Delivery"
        suffixes = suffix_independence("IR.GatedService.TailIndependent")
        if trace is not None:
            from verify_market_history import certify
            # The joint statement covers the model, images and network.
            files = market.emit(source) if create else market.load(source, folder)
            abi, summary, trust = certify(files, trace, None, compare=compare, model=model,
                                          requests=requests, cover=cover)
            report = dict(scope=scope, trust=trust, suffixIndependence=suffixes)
            if cover:
                report["coverage"] = require_coverage(summary.pop("coverage", None))
            if create:
                files["abi.json"] = abi
                market.write(files, folder)
            return dict(**report,
                        sha256={k: hashlib.sha256(v).hexdigest() for k, v in files.items()},
                        replay=dict(**summary, certificateSHA256=trust["sourceProofSHA256"]))
        if model:
            files, trust = market.model_delivery(source, folder, create)
            return dict(scope=scope, trust=trust, suffixIndependence=suffixes,
                        sha256={k: hashlib.sha256(v).hexdigest() for k, v in files.items()})
        files = market.run(source, folder, create=create)
    else:
        from verify_three_pool import run
        files = run(source, folder, export=create)
        scope = "ThreePool.Lifetime+TotalWithChecks"
        suffixes = suffix_independence("IR.FixedEntry.TailIndependent")
    return dict(scope=scope, trust={"policy": "kernel"}, suffixIndependence=suffixes,
                sha256={k: hashlib.sha256(v).hexdigest() for k, v in files.items()})


def perform(args):
    engine = args.engine
    gas = getattr(args, "gas", False)
    history = getattr(args, "history", None)
    trace = getattr(args, "replay", None)
    requests = getattr(args, "requests", None)
    cover = getattr(args, "cover", False)
    compare = getattr(args, "compare", False)
    if trace is not None and engine not in ("market", "market-slices", "three-pool-linked"):
        raise ValueError("--replay requires --engine market, market-slices or three-pool-linked")
    if compare and (trace is None or engine not in ("market", "market-slices")):
        raise ValueError("--compare requires market or market-slices with --replay DIR")
    if history is not None:
        if engine not in ("market-slices", "market-factory"):
            raise ValueError("--history requires --engine market-slices or market-factory")
        from verify_market import bounded
        history = bounded(history, 1000000)
    supported = {"source", "command", "engine", "package", "trust", "gas", "history", "replay",
                 "compare", "requests", "cover"}
    for name, value in vars(args).items():
        if name not in supported and value is not None and value is not False:
            raise ValueError(f"--{name.replace('_', '-')} is unsupported for {engine}")
    model = engine == "market" and getattr(args, "trust", None) == "native"
    if cover:
        if cover is not True:
            raise ValueError("--paths requires an Auto contract")
        cover_inputs(engine, model, trace, requests)
    policy = "native" if trace is not None or model or engine in ("market-slices", "market-factory", "three-pool-linked") else None
    if args.command != "explain" and args.trust != policy:
        if policy:
            raise ValueError(f"{engine} requires --trust native")
        raise ValueError(f"{engine} uses kernel replay only, omit --trust")
    description = ("Market.ModelDelivery for equivalent DSL sources, recorded calls and installed network histories"
                   if model else PROTOCOLS[engine])
    print(f"Profile  {engine} ({description})", flush=True)
    print(f"Trust    {policy or 'kernel'}", flush=True)
    files = selected(engine, args.source, model=model)
    if args.command == "explain":
        if engine in ("market-slices", "market-factory") or model:
            from market_fee import dispatch
            with TemporaryDirectory() as tmp:
                for name, data in files.items():
                    (Path(tmp) / name).write_bytes(data)
                return dispatch(Path(tmp), engine=engine)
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
        if trace is not None:
            trace = snapshot_trace(engine, trace, source / "receipts", compare)
        if requests is not None:
            from verify_market import bounded
            raw = bounded(requests, 4 * 1024 * 1024)
            requests = source / "requests.json"
            requests.write_bytes(raw)
        options = dict(gas=gas, history=history, trace=trace, compare=compare, model=model,
                       requests=requests, cover=cover)
        if create:
            target.parent.mkdir(parents=True, exist_ok=True)
            with TemporaryDirectory(dir=target.parent) as staging:
                out = Path(staging) / "package"
                report = replay(engine, source, out, True, **options)
                if target.exists() or target.is_symlink():
                    raise FileExistsError(target)
                out.rename(target)
        else:
            report = replay(engine, source, target, False, **options)
    if engine == "market":
        from verify_market import history_report
        report["networkHistories"] = history_report()
    print(json.dumps(report, sort_keys=True))

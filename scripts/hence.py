"""Build and independently verify Hence packages from approved source."""
import argparse
import json
import re
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from protocol_package import PROTOCOLS

ROOT = Path(__file__).resolve().parents[1]
ENGINES = {
    "core": "one engine for every contract, with a language and options of its own. "
            "See hence build --engine core --help",
    **PROTOCOLS,
    "checked": "checked arithmetic expression",
    "update": "checked view or update on named state fields",
    "pipeline": "checked expressions with multiple bounded iterations",
    "prepared": "checked expressions followed by bounded iteration",
    "solver": "checked arithmetic with bounded iteration",
    "inventory": "conserved balances in named slots",
    "ledger": "balances and allowances indexed by account",
    "accounts": "trusted Lean Fixed DSL with indexed balances and automatic supply conservation",
    "static": "views forwarded to a fixed external address",
    "library": "binary pure formulas and inline fragments",
    "placement": "compare inline and linked hosts for one pure library method",
    "auto": "general DSL candidate for scalar and entity state",
    "pool": "linked pool and tokens from one deployment declaration",
    "bundle": "explicit CREATE plan and linked calls",
    "project": "Fixed client and local token contracts with joint settlement proofs",
    "cei": "alias for fixed",
    "fixed": "trusted Lean Fixed DSL, flat UInt records, views, updates, events and external word reads",
}


def core_engine(argv):
    """The exit code of a command for the Core engine, or None if another engine is meant.

    Core has its own programs, which define its options, messages and exit codes. This only finds them."""
    pick = argparse.ArgumentParser(add_help=False)
    pick.add_argument("--engine", nargs="?")
    found, rest = pick.parse_known_args(argv)
    if found.engine != "core":
        return None
    command, *more = rest or [None]
    if command in ("build", "verify"):
        import core
        return core.main(rest, "hence")
    if command == "explain":
        import core_explain
        return core_explain.main(more, "hence")
    if command == "prove":
        import core_property
        return core_property.main(more, "hence")
    raise SystemExit("hence: --engine core belongs to explain, build, verify or prove")


def show_profile(info):
    engine = info["engine"]
    print(f"Profile  {engine} ({ENGINES[engine]})\n"
          f"Contract  {info['name']}\n"
          f"Methods  {', '.join(info['methods'])}", flush=True)


def discover(source: Path, *, candidate=False, engine=None, explain=False, announce=None):
    # Ask the actual parsers. The input file is read as bytes, never imported.
    from verify_fixed import run
    info = None
    if explain and announce and engine in (None, "auto"):
        import auto_ambiguity
        if auto_ambiguity.eligible(source.read_bytes()):
            info = auto_ambiguity.discover(source, engine == "auto", announce)
    if info is None:
        run(ROOT, "build", "Hence.Automation.Discovery")
        opts = ["--candidate"] if candidate or explain else []
        if engine == "auto":
            opts.append("--indexed")
        info = json.loads(run(ROOT, "env", "lean", "--run", "scripts/HenceCLI.lean", str(source), *opts))
    if "factoryIndex" in info:
        import auto_relation
        info = dict(info["factoryIndex"], indexed=True)
        auto_relation.describe(info["candidate"]["parsed"])
        if not candidate and not explain:
            del info["candidate"]
    if "unsupportedBook" in info:
        if "indexed" not in info:
            raise ValueError("Unsupported account book. " + info["unsupportedBook"])
        import auto_relation
        fallback = info["indexed"]
        try:
            auto_relation.describe(fallback["candidate"]["parsed"])
        except ValueError as exc:
            raise ValueError(f"Unsupported account book. {info['unsupportedBook']}. {exc}") from exc
        info = dict(fallback, indexed=True)
        if not candidate and not explain:
            del info["candidate"]
    if "error" in info:
        raise ValueError("The contract did not parse.\n"
                         f"  DSL      {info['error']}\n"
                         f"  Checked  {info['checked']}\n"
                         f"  Solver  {info['solver']}\n"
                         f"  Prepared  {info['prepared']}\n"
                         f"  Pipeline  {info['pipeline']}\n"
                         f"  Update  {info['update']}\n"
                         f"  Inventory  {info['inventory']}\n"
                         f"  Static  {info['static']}\n"
                         "For a deployment manifest, pass --engine bundle. The Core engine has its own language, "
                         "pass --engine core for it.")
    if candidate and info["engine"] == "auto":
        contract = info["candidate"]["parsed"]["ast"]["contract"]
        if (info["name"] != contract["name"] or
                info["methods"] != [method["name"] for method in contract["methods"]]):
            raise ValueError("profile disagrees with parsed contract")
    return info


def checked_package(source, folder, verify, *, engine, layout=None):
    import checked
    solver = engine == "solver"
    if engine == "update":
        import checked_update
        checked_update.build()
    elif engine == "pipeline":
        import pipeline
        pipeline.build()
    elif engine == "prepared":
        import prepared
        prepared.build()
    else:
        checked.build()
    raw = source.read_bytes()
    if verify:
        if {p.name for p in folder.iterdir()} != set(checked.FILES):
            raise ValueError("unexpected checked package contents")
        package = {name: (folder / name).read_bytes().decode() for name in checked.FILES}
    elif engine == "update":
        package = checked_update.propose(checked_update.describe(raw), layout)
    elif engine == "pipeline":
        package = pipeline.propose(pipeline.describe(raw))
    elif engine == "prepared":
        package = prepared.propose(prepared.describe(raw))
    else:
        package = checked.propose(raw, checked.describe(raw, solver=solver))
    if engine == "update":
        result = checked_update.check(raw, package, layout)
    else:
        result = checked.check(raw, package, solver=solver, prepared=engine == "prepared",
                               pipeline=engine == "pipeline")
    if not verify:
        folder.mkdir()
        for name, contents in result.items():
            (folder / name).write_text(contents)
    meter = checked.loads(result["meter.json"])
    if engine in ("pipeline", "update"):
        print(f"Gas  deployment {meter['deployment']}\nStages  {meter['stages']}")
    elif solver or engine == "prepared":
        print(f"Gas  deployment {meter['deployment']}")
        print(f"Iteration limit  {meter['limit']}")
    else:
        print(f"Gas  deployment {meter['deployment']}, successful call frame {meter['successFrame']}")


def process(engine, source, folder, verify, *, smt=None, layout_from=None, layout=None,
            at=None, peer=None, peer_package=None, router=None, trust=None, candidate=None, views=None,
            pack=False, gas=False, cover=None):
    if pack and (engine != "auto" or layout_from is not None):
        raise ValueError("--pack requires auto without a pinned layout")
    paired = engine == "static" and views is not None and views["mode"] == "paired"
    if trust and engine not in ("auto", "bundle") and not paired:
        raise ValueError("--trust requires a scalar contract (auto) or its certified --peer-package, or a closed bundle")
    if router is not None and engine != "auto":
        raise ValueError("--router requires a scalar contract (auto)")
    if (at is not None or peer is not None or peer_package is not None) and engine != "static":
        raise ValueError("--at, --peer and --peer-package require a forwarded view (static)")
    if layout is not None and engine != "update":
        raise ValueError("--layout requires a checked state method (update)")
    if layout_from and engine != "auto":
        raise ValueError("--layout-from requires an auto contract")
    if smt and engine != "auto":
        raise ValueError("--smt requires a scalar contract (auto)")
    if engine in ("checked", "solver", "prepared", "pipeline", "update"):
        checked_package(source, folder, verify, engine=engine, layout=layout)
    elif engine == "static":
        if at is None:
            raise ValueError("specify the approved external address with --at 0x...")
        if views is not None and views["mode"] == "views":
            import view_router
            view_router.execute(source, folder, at, peer, views, peer_package=peer_package, verify_only=verify)
        elif paired:
            import view_link
            view_link.execute(source, folder, at, peer, views, peer_package=peer_package,
                              verify_only=verify, trust=trust)
        elif views is not None:
            import library_forward
            library_forward.execute(source, folder, at, peer, views, peer_package=peer_package, verify_only=verify)
        else:
            import static_forward
            static_forward.execute(source, folder, at, peer, peer_package=peer_package, verify_only=verify)
    elif engine == "ledger":
        if verify:
            from verify_ledger import verify as replay
            replay(source, folder)
        else:
            from ledger import build
            build(source, folder)
    elif engine == "inventory":
        import verify_inventory
        raw = source.read_bytes()
        if verify:
            verify_inventory.verify(folder, raw)
        else:
            from inventory import prepare
            folder.mkdir()
            prepare(folder, raw, verify_inventory.parse(raw), None, "auto", None)
    elif engine == "auto":
        if verify:
            from verify_auto import verify as replay
            replay(source, folder, trust=trust, gas=gas, cover=cover)
        else:
            from auto import build, previous
            build(source, folder, smt=smt, pinned=previous(layout_from), router=router, trust=trust,
                  candidate=candidate, pack=pack, gas=gas, cover=cover)
    elif engine == "bundle":
        from bundle import generate, scope
        plan = generate(source, folder, check=verify, trust=trust)
        print(f"{len(plan['items'])} creations, {len(plan['links'])} linked calls, "
              f"{plan['total']} deployment gas")
        print("Execution coverage  " + scope(plan))
    else:
        raise ValueError("unknown compiler profile")


def method_weights(entries):
    if not entries:
        return None
    weights = {}
    for entry in entries:
        match = re.fullmatch(r"([a-zA-Z_][a-zA-Z_0-9]*|0x[0-9a-fA-F]{8})=([0-9]+)", entry)
        if not match:
            raise ValueError("--call-weight expects METHOD=N or 0x1234abcd=N with a nonnegative integer N")
        name, count = match.groups()
        if name.startswith("0x"):
            name = name.lower()
        if name in weights:
            raise ValueError(f"duplicate --call-weight for {name}")
        weights[name] = int(count)
    if not any(weights.values()):
        raise ValueError("--call-weight needs at least one positive count")
    return weights


def fixed_example(path):
    """Only auto-execute a shipped example, using its pinned bytes as input."""
    if (path.absolute().parent == ROOT / "examples/fixed" and
            re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*[.]lean", path.name) and
            not path.is_symlink()):
        try:
            example = subprocess.check_output(
                ["git", "cat-file", "blob", f"HEAD:examples/fixed/{path.name}"],
                cwd=ROOT, stderr=subprocess.DEVNULL)
            if example == path.read_bytes():
                return example
        except (OSError, subprocess.CalledProcessError):
            pass
    raise ValueError("Lean source executes local commands. For an approved Fixed source "
                     "use --engine fixed. Only unchanged examples/fixed files in a checkout "
                     "are recognized automatically.")


def publication_profile(args, source):
    """Select a checker. A package hint can never discharge a proof obligation."""
    import fixed_views
    if args.guarded:
        if args.command == "verify" and fixed_views.pair_layout(source.read_text()):
            import fixed_pair_certificate
            if fixed_pair_certificate.direct(fixed_views._image(args.package, "runtime")):
                raise ValueError("--guarded rejects direct entry")
        return False
    common = {"command", "engine", "source", "package", "trust", "closed_peers", "optimize"}
    deploy_only = getattr(args, "expected_calls", None) == 0
    if (getattr(args, "call_history", None) or deploy_only) and fixed_views.fixed_source.profile(source.read_text()):
        common.add("expected_calls" if deploy_only else "call_history")
    extra = [key for key, value in vars(args).items()
             if key not in common and value is not None and value is not False]
    if extra:
        option = "--" + extra[0].replace("_", "-")
        if args.closed_peers:
            raise ValueError(f"--closed-peers cannot be combined with {option}")
        print(f"Fixed layout selected by {option}. Using the standard history certificate.", flush=True)
        return False
    if args.closed_peers:
        return True
    if args.command == "verify":
        # Old Fixed packages have no guardedEntry field. Both checkers reconstruct
        # every file from local sources. Never try another checker after a failure.
        path = args.package / "assumptions.json"
        if not path.is_file():
            return False
        manifest = json.loads(path.read_bytes())
        if not isinstance(manifest, dict):
            raise ValueError("invalid Fixed assumptions")
        if manifest.get("peer") == "closed":
            raise ValueError("verification requires the approved --closed-peers catalog")
        return "guardedEntry" in manifest
    if getattr(args, "optimize", False) and fixed_views.pair_layout(source.read_text()):
        # The optimized pair pipeline also selects direct entry for local
        # contracts and shares the exact package format with certify.
        return False
    return True


def perform(args, source):
    if args.engine in ("library", "placement"):
        import place
        return place.execute(args, source)
    cover = getattr(args, "cover", None)
    if cover is not None and args.engine is None and re.match(rb"\s*deploy\b", source.read_bytes()):
        raise ValueError("--cover and --paths require an Auto contract")
    calls = getattr(args, "expected_calls", None)
    weights = method_weights(getattr(args, "call_weight", None))
    if args.engine == "pool" or (args.engine is None and re.match(rb"\s*deploy\b", source.read_bytes())):
        if getattr(args, "call_history", None):
            raise ValueError("--call-history requires Fixed or a source account book")
        from pool_project import execute
        return execute(args, source, weights)
    if weights and args.engine not in ("fixed", "accounts"):
        raise ValueError("--call-weight requires --engine fixed or accounts")
    if calls is not None and args.engine not in ("fixed", "accounts"):
        if calls != 0 or args.engine not in (None, "auto"):
            raise ValueError("--expected-calls requires --engine fixed or accounts, or 0 for source books")
        if args.guarded or getattr(args, "gas", False) or getattr(args, "call_history", None):
            raise ValueError("source account book --expected-calls 0 needs automatic entry without --gas or --call-history")
    if args.engine == "project":
        import fixed_project
        unsupported = ("workload", "auto_pack", "layout", "at", "peer", "peer_package",
                       "pack", "layout_from", "router", "smt")
        if any(getattr(args, k, None) not in (None, False) for k in unsupported):
            raise ValueError("project accepts a manifest and optional --trust")
        return fixed_project.run(args.command, source, getattr(args, "package", None),
                                 getattr(args, "trust", None))
    if args.engine == "accounts":
        import account_package
        unsupported = ("workload", "auto_pack", "layout", "at", "peer", "peer_package",
                       "pack", "layout_from", "router", "smt", "trust")
        if any(getattr(args, k, None) is not None and getattr(args, k) is not False for k in unsupported):
            raise ValueError("accounts uses kernel replay with the standard Ledger layout")
        return account_package.run(args.command, source, getattr(args, "package", None),
                                   expected_calls=calls, call_weights=weights)
    if args.engine == "fixed":
        import fixed_views
        unsupported = ("workload", "auto_pack", "layout", "at", "peer", "peer_package",
                       "pack", "layout_from", "router", "smt")
        if any(getattr(args, k, None) is not None and getattr(args, k) is not False
               for k in unsupported):
            raise ValueError("fixed accepts only --trust, --optimize, --expected-calls, --call-weight, --call-history, --zero-transfer-percent, --gas, --requests, --direct-entry, --mixed-jumps, --compact-debits, --fuse-widths, --compact-indexed, --compact-pairs, --skip-unlimited, --place-methods, --share-payments "
                             "and --allow-constructor-suffix")
        if publication_profile(args, source):
            import publication
            hints = {"optimize": True} if getattr(args, "optimize", False) else {}
            if calls == 0:
                hints["deploy_only"] = True
            if getattr(args, "call_history", None):
                hints["history"] = fixed_views.call_rows(args.call_history)
            return publication.run(args.command, source, getattr(args, "package", None),
                                   getattr(args, "trust", None), args.closed_peers, **hints)
        requests = getattr(args, "requests", None)
        return fixed_views.run(args.command, source, getattr(args, "package", None),
                               getattr(args, "trust", None), expected_calls=calls, call_weights=weights,
                               guarded=not getattr(args, "direct_entry", False),
                               compact_pairs=getattr(args, "compact_pairs", False),
                               skip_unlimited=getattr(args, "skip_unlimited", False),
                               optimize=getattr(args, "optimize", False),
                               place_methods=getattr(args, "place_methods", False),
                               call_history=(fixed_views.call_rows(args.call_history)
                                             if getattr(args, "call_history", None) else None),
                               compact_indexed=getattr(args, "compact_indexed", False),
                               share_payments=getattr(args, "share_payments", False),
                               fuse_widths=getattr(args, "fuse_widths", False),
                               compact_debits=getattr(args, "compact_debits", False),
                               mixed_jumps=getattr(args, "mixed_jumps", False),
                               zero_transfer_percent=getattr(args, "zero_transfer_percent", 0),
                               allow_constructor_suffix=getattr(args, "allow_constructor_suffix", False),
                               gas=getattr(args, "gas", False),
                               requests=requests.read_bytes() if requests is not None else None)
    candidate = None
    views = None
    if args.engine == "bundle":
        import bundle
        bundle.build()
        engine = "bundle"
        print(f"Profile  {engine} ({ENGINES[engine]})", flush=True)
        if args.command == "explain":
            plan = bundle.plan(source)
            print("Requested coverage  " + bundle.scope(plan))
            for item in plan["items"]:
                print(f"  {item['name']}  {item['address']}  nonce {item['nonce']}")
            return
    else:
        reuse = args.command == "build" and args.engine in (None, "auto")
        info = discover(source, candidate=reuse, engine=args.engine, explain=args.command == "explain",
                        announce=None if getattr(args, "guarded", False) else show_profile)
        candidate = info.get("candidate")
        engine = info["engine"]
        if cover is not None and engine != "auto":
            raise ValueError("--cover and --paths require an Auto contract")
        if calls is not None and engine != "book":
            raise ValueError("--expected-calls requires --engine fixed or accounts, or 0 for source books")
        if getattr(args, "call_history", None) and engine != "book":
            raise ValueError("--call-history requires Fixed or a source account book")
        if getattr(args, "guarded", False) and engine != "book":
            raise ValueError("--guarded requires Fixed or a source account book")
        if engine == "book" and args.engine in (None, "auto"):
            print(f"Contract  {info['name']}\nMethods  {', '.join(info['methods'])}", flush=True)
            if args.command == "explain":
                import publication
                publication.explain_book(source.read_bytes(), guarded=args.guarded)
                print("The verifier checks constructor, getter and writer bodies against the source interpreter.")
                print("Static writers preserve the order of typed guards and the first attempted effect.")
                return
            import fixed_source
            from verify_fixed import run
            run(ROOT, "build", fixed_source.MODULE)
            result = perform(argparse.Namespace(**(vars(args) | {"engine": "fixed"})),
                             fixed_source.materialize(source))
            print("STATICCALL entry agrees with the parsed rules for all decoded methods on valid books.")
            print("Getter bodies agree with the source interpreter.")
            print("Constructor and non-static writes satisfy source equations, events and errors.")
            return result
        if engine == "static":
            if len(info["methods"]) > 1:
                views = info
            # A pinned scalar package selects the Auto verifier, even for signatures
            # also supported by a pure library. No fallback on verification error.
            package = getattr(args, "peer_package", None)
            if info["mode"] == "certified" and package and (package / "AutoProof.lean").is_file():
                views = dict(info, mode="paired")
        if args.engine and args.engine != engine:
            raise ValueError(f"expected profile {args.engine}, source selects {engine}")
        if "probe" not in info:
            show_profile(info)
        if info.get("indexed"):
            import auto_relation
            auto_relation.options(args)
            print(auto_relation.explanation(), flush=True)
            if args.command == "explain":
                return
        if engine == "static" and info.get("evidence"):
            import view_router
            view_router.show(info["evidence"])
        if args.command == "explain":
            if engine == "auto":
                import auto_explain
                import auto_ambiguity
                problem = auto_ambiguity.diagnose(bytes(candidate["raw"]), candidate["parsed"],
                                                  probe=info.get("probe"))
                if problem:
                    raise ValueError(problem)
                print(auto_explain.describe(candidate["parsed"]))
            if engine == "static":
                if "arity" in info:
                    print(f"Arguments  {info['arity']} uint256")
                print(f"Peer  {info['peer']} (--at required)")
                hint = {"abi":"ABI only", "assumed":"conditional result requires a promise",
                        "views":"per-method ABI and explicit assumptions for successful replies",
                        "paired":"scalar peer (--peer source.hence and --peer-package DIR required)",
                        "certified":"checked bytecode (--peer source.hence required, --peer-package DIR pins a build)"}
                if views:
                    hint["certified"] = "binary pure library (--peer source.hence required, --peer-package DIR pins a build)"
                print(f"Evidence  {hint[info['mode']]}")
                if info["mode"] == "certified":
                    print("A scalar peer requires both --peer and --peer-package.")
                if info["mode"] in ("paired", "certified"):
                    print("For scalar peers, match the original --trust option. Omit it for strict replay.")
            if engine == "update":
                print(f"Fields  {', '.join(info['fields'])}")
                print(f"Writes  {', '.join(info['writes']) or 'none'}")
                print(f"Block timestamp  {info['timed']}")
            if engine in ("pipeline", "update"):
                print(f"Stages  {info['stages']}")
            if engine in ("solver", "prepared"):
                print(f"Iteration limit  {info['limit']}\nAbsolute tolerance  {info['epsilon']}")
            return

    layout = None
    if args.layout:
        import checked
        layout = checked.loads(args.layout.read_text())
        if not isinstance(layout, dict):
            raise ValueError("--layout expects a JSON object")
    folder = args.package.absolute()
    peer_package = getattr(args, "peer_package", None)
    if args.command == "verify":
        if (folder.is_symlink() or not folder.is_dir() or
                any(p.is_symlink() or not p.is_file() for p in folder.iterdir())):
            raise ValueError("expected a package directory of regular files")
    gas = getattr(args, "gas", False)
    if args.workload is not None or args.auto_pack:
        if args.auto_pack and getattr(args, "pack", False):
            raise ValueError("choose either --auto-pack or --pack")
        if engine != "auto" or any(getattr(args, k, None) is not None for k in (
                "layout", "layout_from", "smt", "at", "peer", "peer_package", "router")):
            flag = "--auto-pack" if args.auto_pack else "--workload"
            raise ValueError(f"{flag} requires auto without a fixed router, layout, peer or SMT solver")
        import auto_tune
        auto_tune.run(source, folder, args.workload, verify=args.command == "verify", trust=args.trust,
                      candidate=candidate, pack=getattr(args, "pack", False), auto_pack=args.auto_pack, gas=gas, cover=cover)
    elif args.command == "verify":
        process(engine, source, folder, True, layout=layout, at=args.at, peer=args.peer,
                peer_package=peer_package, trust=args.trust, views=views, gas=gas, cover=cover)
    else:
        if folder.exists() or folder.is_symlink():
            raise ValueError(f"output already exists at {folder}. Use verify or choose a new path.")
        folder.parent.mkdir(parents=True, exist_ok=True)
        with TemporaryDirectory(dir=folder.parent) as tmp:
            target = Path(tmp) / "package"
            process(engine, source, target, False, smt=args.smt, layout_from=args.layout_from,
                    layout=layout, at=args.at, peer=args.peer, peer_package=peer_package,
                    router=args.router, trust=args.trust,
                    candidate=candidate, views=views, pack=args.pack, gas=gas, cover=cover)
            target.rename(folder)
    print(f"Verified  {folder}")


def migration_addresses(raw):
    if any(not re.fullmatch(r"0x[0-9a-fA-F]{1,40}", a) for a in raw):
        raise ValueError("--migration-proxy expects 0x-prefixed 160-bit addresses")
    return tuple(int(a, 16) for a in raw)


def migration_route(args):
    addresses = creation = None
    if args.migration_create is not None:
        admin, creator, nonce = args.migration_create
        if (any(not re.fullmatch(r"0x[0-9a-fA-F]{1,40}", a) for a in (admin, creator))
                or not re.fullmatch(r"[0-9]{1,20}", nonce)):
            raise ValueError("--migration-create expects two hex addresses and a decimal starting nonce")
        creation = (int(admin, 16), int(creator, 16), int(nonce))
    if args.migration_proxy is not None:
        addresses = migration_addresses(args.migration_proxy)
    return addresses, creation


def main():
    code = core_engine(sys.argv[1:])
    if code is not None:
        raise SystemExit(code)
    parser = argparse.ArgumentParser(prog="hence", description=__doc__, epilog="""Examples
  hence examples
  hence build examples/core/Lender.hence .work/Lender --engine core
  hence verify examples/core/Lender.hence .work/Lender --engine core
  hence explain examples/checked/Square.hence
  hence build examples/checked/Square.hence .work/Square
  hence verify examples/checked/Square.hence .work/Square
  hence build examples/checked/update/Pair.hence .work/Pair --engine update
  hence build examples/fixed/Registry.lean .work/Registry --engine fixed --trust native
  hence build examples/historical .work/Exchange --engine market
  hence build examples/historical/ThreePool.hence .work/Linked --engine three-pool-linked --trust native --gas
  hence build plan.json .work/Release --engine bundle
  hence build examples/fixed/Market.json .work/Market --engine project --trust native
""", formatter_class=argparse.RawDescriptionHelpFormatter)
    actions = parser.add_subparsers(dest="command", required=True)
    actions.add_parser("examples", help="copy the bundled contracts into a new ./examples directory")
    demo = actions.add_parser("demo", help="check bundled DeFi examples and reject faulty implementations")
    demos = demo.add_subparsers(dest="demo", required=True)
    incidents = demos.add_parser("incidents", help="check four accounting rules")
    incidents.add_argument("--case", choices=("Solvency", "ShareBurn", "Ballot", "Exercise"))
    incidents.add_argument("--out", type=Path, help="keep the verified packages here")
    demos.add_parser("exact-out", help="check scaling and rounding faults")
    demos.add_parser("arbitrage", help="check a no-arbitrage theorem on the Stable specification alone")

    def build_options(cmd):
        cmd.add_argument("--optimize", action="store_true",
                         help="Fixed: use auto-latest. Minimize deployment unless a call forecast is given. "
                              "Use direct entry only for local pair tables when the proof permits it. "
                              "With --call-history also price skipping unlimited allowance writes. Use --skip-unlimited to force it.")
        cmd.add_argument("--share-payments", action="store_true",
                         help="Fixed: price a common strict CALL and acknowledgement across input widths.")
        cmd.add_argument("--place-methods", action="store_true",
                         help="Fixed: price shared block placement and deeper collision chains.")
        cmd.add_argument("--compact-pairs", action="store_true",
                         help="Fixed: share pair and scalar read exits and reuse hash scratch constants.")
        cmd.add_argument("--skip-unlimited", action="store_true",
                         help="Fixed: skip the allowance write for unlimited indexed transfers.")
        cmd.add_argument("--compact-indexed", action="store_true",
                         help="Fixed: price shared exits, compact allowances and precomputed hot pair masks.")
        cmd.add_argument("--fuse-widths", action="store_true",
                         help="Fixed: share one SHR/JUMPI between two local address arguments.")
        cmd.add_argument("--compact-debits", action="store_true",
                         help="Fixed: compare available funds before SUB on local moves with indexed logs.")
        cmd.add_argument("--mixed-jumps", action="store_true",
                         help="Fixed: price compact PUSH1/PUSH2 linear dispatch. "
                              "The verifier recovers the final layout from the bytecode.")
        cmd.add_argument("--direct-entry", action="store_true",
                         help="Fixed local pair tables only: omit the entry lock check. "
                              "Prove no external calls and a free lock throughout the history. "
                              "Allowed for a local --peer in mixed-table links.")
        cmd.add_argument("--allow-constructor-suffix", action="store_true",
                         help="Fixed only: accept extra deployment bytes after all required ABI words. "
                              "Default: require the exact argument length.")
        cmd.add_argument("--call-history", type=Path, metavar="REQUESTS.json",
                         help="Infer selector frequencies from requests with from, data and optional value fields. "
                              "Fixed and direct local account books only. Books also price zero debits and unlimited allowances. "
                              "A compiler hint only, independent of the proof scope.")
        cmd.add_argument("--call-weight", action="append", metavar="METHOD=N",
                         help="Stable: optimize the shared address path using swapAB=N etc. "
                              "Fixed or accounts with 1–64 methods: use a method name for known selectors "
                              "(including reverts) or 0x1234abcd=N for an unknown selector. Right-pad short "
                              "inputs with zeros. Unlisted weights are zero. Total defaults to the count sum.")
        cmd.add_argument("--zero-transfer-percent", type=int, metavar="PCT", default=argparse.SUPPRESS,
                         help="Fixed: estimated fraction of indexed balance transfers with amount 0 "
                              "(integer 0–100). Requires a call forecast. Affects optimization only.")
        cmd.add_argument("--expected-calls", type=int, metavar="N",
                         help="Fixed or accounts with 1–64 methods: optimize deploy + N calls. "
                              "Without weights assume uniform hits. Compare indexed layouts above 22 methods "
                              "(0 for deploy only, omit for default dispatch). "
                              "Direct source account books accept 0 for deployment pricing only.")

    for name, help_text in (("explain", "show the selected profile without building a package"),
                            ("build", "create a fresh package after kernel replay"),
                            ("verify", "check an existing package against the approved source")):
        cmd = actions.add_parser(name, help=help_text)
        cmd.add_argument("source", type=Path, help=".hence file, trusted Fixed .lean source, bundle manifest or protocol directory")
        policy = cmd.add_mutually_exclusive_group()
        policy.add_argument("--closed-peers", type=Path, metavar="JSON",
                            help="Fixed: require a closed call graph with approved addresses and runtimes")
        policy.add_argument("--guarded", action="store_true",
                            help="Fixed: require the original guarded history profile. "
                                 "By default the compiler tries to prove safe publication.")
        if name == "explain":
            cmd.add_argument("--trust", choices=("native",), default=argparse.SUPPRESS,
                             help="market only: check equivalent DSL sources. Omit for byte-exact reference sources.")
        else:
            cmd.add_argument("package", type=Path, help="package directory")
            cmd.add_argument("--trust", choices=("native", "z3", "cvc5"),
                             help="enable native Lean evaluation and optionally one SMT solver for auto. "
                                  "For a certified scalar peer, repeat its exact build policy. "
                                  "Closed bundles support native evaluation for runtime coverage only")
            cmd.add_argument("--qualify", action="store_true",
                             help="Auto: require gas bounds and a successful path per method. "
                                  "Use --paths to supply the calls.")
            coverage = cmd.add_mutually_exclusive_group()
            coverage.add_argument("--cover", action="store_true", default=argparse.SUPPRESS,
                                  help="Auto: require a certified success path to every entry. "
                                       "market, market-factory and three-pool-linked: require every pool entry to succeed "
                                       "in the retained --requests journal or, if omitted, --replay")
            coverage.add_argument("--paths", type=Path, dest="cover", metavar="JSON", default=argparse.SUPPRESS,
                                  help="Auto: certify supplied entry paths instead of searching")
            cmd.add_argument("--gas", action="store_true", default=argparse.SUPPRESS,
                             help="three-pool-linked, fixed and auto: include checked gas bounds, assumptions "
                                  "and unknowns in the final JSON for these exact images")
            cmd.add_argument("--replay", type=Path, default=argparse.SUPPRESS, metavar="DIR",
                             help="check Cancun receipts and exact gas on market, market-slices or three-pool-linked "
                                  "with --trust native")
            cmd.add_argument("--requests", type=Path, default=argparse.SUPPRESS, metavar="JSON",
                             help="fixed: with --gas --trust native, check independent calls from the "
                                  "client constructor result and seeded Token.code balances and allowances "
                                  "(no shared kernels or live chain data). "
                                  "three-pool-linked: execute deployments and requests, or a request "
                                  "array from the --replay CREATE prefix. "
                                  "market-factory: check deployments, registrations and trading inputs together. "
                                  "market: replay a fresh array from the five verified deployments with --replay DIR")
            cmd.add_argument("--compare", action="store_true", default=argparse.SUPPRESS,
                             help="for market and market-slices with --replay, also check the historical V1 run and prefix costs")
            cmd.add_argument("--history", type=Path, default=argparse.SUPPRESS,
                             help="market-slices or market-factory: include a concrete deployment and request history in the certificate")
            cmd.add_argument("--workload", type=Path,
                             help="auto only: select and replay measured images against weighted transactions")
            cmd.add_argument("--auto-pack", action="store_true",
                             help="auto only: compare storage layouts on Anvil using --workload or sample calls")
            cmd.add_argument("--layout", type=Path, help="pin all named state slots for update via JSON")
            cmd.add_argument("--at", help="approved 20-byte target for a forwarded view or library placement")
            cmd.add_argument("--method", default=argparse.SUPPRESS,
                             help="placement: project this public library method into both clients")
            cmd.add_argument("--sender", default=argparse.SUPPRESS,
                             help="placement: certify three CREATEs from this address instead of using --at")
            cmd.add_argument("--nonce", type=int, default=argparse.SUPPRESS,
                             help="placement: initial nonce for --sender (default 0)")
            cmd.add_argument("--peer", type=Path, help="approved source for via ... certified")
            cmd.add_argument("--peer-package", type=Path,
                             help="pin the exact peer package, required for scalar peers")
        if name == "build":
            build_options(cmd)
            cmd.add_argument("--pack", action="store_true", help="pack bounded scalar pairs in auto")
            cmd.add_argument("--layout-from", type=Path, help="reuse named slots and entity banks from an auto package")
            cmd.add_argument("--router", choices=("local", "fused", "compact", "linear", "grouped"),
                             help="choose a small-contract dispatcher in auto")
            cmd.add_argument("--smt", choices=("z3", "cvc5"),
                             help="use an optional solver to eliminate implied debit guards in auto")
        cmd.add_argument("--engine", choices=ENGINES,
                         help="require this profile. Fixed (alias cei), project and accounts run trusted Lean "
                              "source. Unchanged examples/fixed/*.lean from Git select Fixed automatically.")
    prop = actions.add_parser("prove", help="check a property directly against the DSL relation")
    prop.add_argument("source", type=Path)
    prop.add_argument("--engine", choices=("auto", "fixed", "core"), default="auto",
                      help="fixed executes a trusted local Lean source. core reads the properties from a .hence file, "
                           "see hence prove --engine core --help")
    certify = actions.add_parser("certify", help="build a Fixed package and certify additional claims in one run")
    build_options(certify)
    certify.add_argument("source", type=Path, help="trusted local Fixed source")
    certify.add_argument("directory", type=Path, help="new output directory")
    certify.add_argument("--engine", choices=("fixed",), required=True)
    certify.add_argument("--pair-scope", type=Path, metavar="REQUESTS.json",
                         help="prove storage key separation for all direct calls using only pairs in the sample")
    certify.add_argument("--link-token", action="store_true", help="certify every endpoint against the ERC20 image and its ordered effects")
    orders = prop.add_mutually_exclusive_group(required=True)
    orders.add_argument("--property", nargs=2, metavar=("RULE", "METHOD"),
                        help="pure library method: floor-quotient or between-inputs, optionally on both placements")
    prop.add_argument("--at", help="with --property and --package, approved library address")
    prop.add_argument("--sender", help="with --property and --package, approved three-CREATE sender")
    prop.add_argument("--nonce", type=int, help="initial nonce for --sender (default 0)")
    prop.add_argument("--peer-package", type=Path, help="pin the same library as the requested placement")
    orders.add_argument("--nondecreasing-ratio", nargs=2, metavar=("ASSETS", "SHARES"),
                        help="compare two UInt fields exactly across histories, with zero shares terminal "
                             "(strict or --trust native)")
    orders.add_argument("--indexed-relation", metavar="NAME",
                        help="prove bounded indexed storage for a binary relation on all Auto model steps")
    prop.add_argument("--capacity", metavar="N", type=int,
                      help="permanent right-key IDs for --indexed-relation, default 2^95 - 2")
    orders.add_argument("--conserves-supply", action="store_true",
                        help="prove initial issuance and conservation for every account book history")
    orders.add_argument("--no-round-trip", action="store_true",
                        help="prove the aggregate token loss property of a full Stable .hence model")
    orders.add_argument("--relation", metavar="NAME",
                        help="prove a named relation on successful checked calls in a trusted Lean model")
    claims = certify.add_mutually_exclusive_group()
    for group in (orders, claims):
        help_text = "Fixed rules file with a measure, post and sends clauses"
        if group is claims:
            help_text += " and optional token, distinct, product, liquidity and funded clauses"
        group.add_argument("--rules", type=Path, action="append", help=help_text)
    for order in ("nondecreasing", "nonincreasing", "constant"):
        for group in (orders, claims):
            group.add_argument("--" + order, metavar="EXPR", dest=order,
                               help="UInt expression over contract fields, e.g. 'x * y'")
    certify.add_argument("--post", nargs=2, action="append", default=[], metavar=("METHOD", "CONDITION"),
                         help="check a successful transition, repeat for multiple claims")
    for group, options in ((orders, {}), (certify, dict(action="append", default=[]))):
        group.add_argument("--sends", nargs=2, metavar=("METHOD", "CALLS"), **options,
                           help="exact ordered transfer/transferFrom calls with true replies on success")
    orders.add_argument("--post", nargs=2, metavar=("METHOD", "CONDITION"),
                        help="Fixed successful transition, e.g. --post sellX 'result.y + args.minY <= y'")
    orders.add_argument("--bound", metavar="EXPR<=N",
                        help="Fixed UInt upper bound, including initialization")
    prop.add_argument("--assume", metavar="GETTER<=LIMIT", action="append", default=[],
                      help="with --bound, constrain successful uint256 view replies at any target. "
                           "Use a decimal limit or a zero-based uint256 argument in the outgoing ABI, "
                           "e.g. 'count()<=100' or 'quote(address,uint256)<=arg[1]'")
    prop.add_argument("--out", type=Path, help="save the Lean proof or select an existing proof for --check")
    prop.add_argument("--check", action="store_true",
                      help="recheck the proof at --out without executing supplied Lean. Stable "
                           "--no-round-trip or Auto with "
                           "--constant, --nondecreasing, --nonincreasing, --nondecreasing-ratio, "
                           "--conserves-supply, --property or --indexed-relation")
    prop.add_argument("--package", type=Path, help="also lift the proof to this package")
    prop.add_argument("--requests", type=Path, dest="book_requests", metavar="CALLS.json",
                      help="verify one ordered history with --conserves-supply --package and --trust native")
    migration = actions.add_parser("migrate-indexed",
                                   help="verify proxy upgrade() for two indexed models and optional runtime histories")
    migration.add_argument("earlier", type=Path, help="original indexed DSL source")
    migration.add_argument("later", type=Path, help="replacement indexed DSL source")
    migration.add_argument("--indexed-relation", metavar="NAME", required=True, help="the unique ordered pair table")
    migration.add_argument("--capacity", type=int, required=True, help="existing permanent column limit")
    migration.add_argument("--new-capacity", type=int, help="same or larger limit, requires empty added columns")
    migration.add_argument("--package", type=Path, help="also verify the earlier indexed Auto runtime and history")
    migration.add_argument("--new-package", type=Path, help="also verify the replacement indexed Auto runtime and history")
    route = migration.add_mutually_exclusive_group(required=True)
    route.add_argument("--migration-proxy", nargs=3, metavar=("ADMIN", "FIRST", "SECOND"),
                       help="pin three distinct ordinary hex addresses in the proxy runtime")
    route.add_argument("--migration-create", nargs=3, metavar=("ADMIN", "SENDER", "NONCE"),
                       help="verify three consecutive CREATE addresses, requires --migration-init")
    migration.add_argument("--migration-init", type=Path, metavar="FILE.hex",
                           help="prove deployment of both packages and this proxy constructor")
    migration.add_argument("--migration-code", type=Path, required=True, metavar="FILE.hex",
                           help="write or recheck the exact proxy runtime")
    migration.add_argument("--out", type=Path, required=True, help="write or recheck a joint Lean proof")
    migration.add_argument("--check", action="store_true", help="read-only replay of the proof and runtime")
    migration.add_argument("--trust", choices=("native",), help="allow and inventory native Lean decisions")
    up = actions.add_parser("upgrade", help="prove storage compatibility of two packages")
    up.add_argument("--engine", choices=("auto", "fixed"), default="auto",
                    help="fixed executes the two trusted local Lean sources")
    up.add_argument("--migrate-layout", action="store_true",
                    help="auto only, prove a snapshot storage transformation for the new layout")
    up.add_argument("--migration-code", type=Path, metavar="FILE.hex",
                    help="with --migrate-layout, prove and emit migration runtime. Unguarded unless "
                         "--migration-proxy or --migration-create is supplied")
    route = up.add_mutually_exclusive_group()
    route.add_argument("--migration-proxy", nargs=3, metavar=("ADMIN", "FIRST", "SECOND"),
                       help="with --migration-code, emit one-time upgrade() proxy runtime for initialized "
                            "storage and two installed implementations. Use three distinct hex addresses")
    route.add_argument("--migration-create", nargs=3, metavar=("ADMIN", "SENDER", "NONCE"),
                       help="with --migration-init and --migration-code, prove three consecutive CREATE "
                            "addresses. Use hex addresses and a decimal starting nonce")
    up.add_argument("--migration-init", type=Path, metavar="FILE.hex",
                    help="prove and emit proxy initcode using the first version's constructor. "
                         "Append its ABI arguments when deploying. Funded certificates "
                         "require two argument-free constructors")
    up.add_argument("--migration-reader", action="append", nargs=2, type=Path, default=[],
                    metavar=("SOURCE", "PACKAGE"),
                    help="with --migration-create, recheck a certified scalar view router through both "
                         "proxy versions. Repeat for each reader")
    up.add_argument("--funded", action="store_true",
                    help="with --migration-create and two --gas builds, certify sufficient frame gas "
                         "for --migration-reader clients or every old method with --keep-behavior")
    up.add_argument("--keep-behavior", action="store_true",
                    help="include --keep-abi and compare old DSL methods on the same transcript")
    up.add_argument("--keep-abi", action="store_true",
                    help="retain published methods, returns, view flags and indexed event fields")
    up.add_argument("--pair-scope", type=Path, metavar="REQUESTS.json",
                    help="prove separation for the union of both Fixed versions' pair keys")
    proxy = up.add_mutually_exclusive_group()
    proxy.add_argument("--proxy", type=Path, metavar="HISTORY.json",
                       help="Fixed local pair tables: certify proxy creation and calls across an authorized "
                            "upgrade. Include creation.nonce to also verify both implementation CREATEs")
    proxy.add_argument("--proxy-config", nargs=3, metavar=("ADMIN", "FIRST", "SECOND"),
                       help="Fixed local pair tables: certify the proxy constructor and arbitrary direct calls "
                            "without an example. Supply three distinct 20-byte hex addresses")
    up.add_argument("--proxy-init", type=Path, metavar="INIT.hex",
                    help="write verified creation bytes, including constructor arguments with --proxy "
                         "and excluding them with --proxy-config")
    up.add_argument("earlier", type=Path, help="original source")
    up.add_argument("first", type=Path, help="original package")
    up.add_argument("later", type=Path, help="replacement source")
    up.add_argument("second", type=Path, help="replacement package")
    up.add_argument("--out", type=Path, help="joint Lean proof to write, or to read with --check")
    up.add_argument("--check", action="store_true",
                    help="Auto only, verify existing --out and any specified hex files without writing them. "
                         "Repeat the original policy, placement, reader and trust options")
    pair = actions.add_parser("link", help="prove a Fixed client against a verified Fixed or Accounts package")
    pair.add_argument("client", type=Path, help="trusted Fixed client source")
    pair.add_argument("package", type=Path, help="compiled client")
    pair.add_argument("peer", type=Path, help="trusted Lean provider source")
    pair.add_argument("peer_package", type=Path, help="compiled peer")
    pair.add_argument("--peer-engine", choices=("fixed", "accounts"), default="fixed",
                      help="use accounts for indexed getters and delegated transfers")
    pair.add_argument("--out", type=Path, help="write the joint Lean proof on success")
    roles = actions.add_parser("link-roles", help="prove per-field links to Fixed getters, Accounts and ERC20 tokens")
    roles.add_argument("client", type=Path)
    roles.add_argument("package", type=Path)
    roles.add_argument("--peer", action="append", nargs=3, metavar=("FIELD", "SOURCE", "PACKAGE"),
                       default=[], help="bind a verified Fixed provider. Mixed-table links also accept local "
                                        "--direct-entry providers and verify gate freedom from client activation.")
    roles.add_argument("--pair-scope", type=Path, metavar="CLIENT.json",
                       help="prove key separation for the mixed-table client of --peer roles")
    roles.add_argument("--peer-scope", type=Path, metavar="PROVIDERS.json",
                       help="prove key separation for setup, direct calls and child calls at each mixed-table --peer")
    flows = roles.add_mutually_exclusive_group()
    flows.add_argument("--flow-rules", type=Path, metavar="FILE", action="append",
                       help="prove swap and liquidity rules against client storage and verified --peer token balances")
    flows.add_argument("--infer-flows", action="store_true",
                       help="infer and prove swap or liquidity rules for every sequence method using --peer tokens")
    roles.add_argument("--account", action="append", nargs=3, metavar=("FIELD", "SOURCE", "PACKAGE"),
                       default=[], help="bind reads and bool-returning calls to a verified Accounts provider")
    for command in (roles, certify):
        command.add_argument("--token", action="append", metavar="FIELD", default=[],
                             help="link an address field to the certified ERC20 image. Repeat for each token")
        command.add_argument("--distinct", action="append", nargs=2, metavar=("LEFT", "RIGHT"), default=[],
                             help="prove that successful deployment assigns different addresses to two "
                                  "linked fields. Repeat for each pair")
        command.add_argument("--product", action="append", nargs=5, default=[],
                             metavar=("METHOD", "INPUT", "OUTPUT", "FEE", "SCALE"),
                             help="prove the product rule for a swap between two --token fields "
                                  "(e.g. sellX coinX coinY 997 1000). Repeat for each method")
    roles.add_argument("--funded", action="store_true",
                       help="also certify sufficient frame gas for token methods, including "
                            "interleaved reads and payments (only --token roles)")
    roles.add_argument("--out", type=Path, help="write the joint Lean proof on success")
    token_link = actions.add_parser("link-token", help="prove a Fixed client against the certified ERC20 image")
    token_link.add_argument("client", type=Path, help="trusted local Fixed client source")
    token_link.add_argument("package", type=Path, help="compiled Fixed client")
    for command in (token_link, certify):
        command.add_argument("--funded", action="store_true", help="also certify sufficient frame gas for token methods")
        command.add_argument("--creation", type=Path, help="token creation hex, defaults to backend/token.creation.hex")
        command.add_argument("--runtime", type=Path, help="token runtime hex, defaults to backend/token.runtime.hex")
    token_link.add_argument("--out", type=Path, help="write the joint Lean proof on success")
    for command in (prop, up, pair, roles, token_link, certify):
        command.add_argument("--trust", choices=("native", "z3", "cvc5"),
                             help="allow native Lean evaluation and optionally trust one SMT solver")
    args = parser.parse_args()
    if args.command == "examples":
        import shutil
        try:
            shutil.copytree(ROOT / "examples", "examples", ignore=shutil.ignore_patterns("__pycache__"))
        except OSError as exc:
            parser.exit(1, f"hence: {exc}\n")
        print("Created examples/")
        return
    approved = None
    if args.command in ("explain", "build", "verify"):
        if args.engine != "placement" and any(hasattr(args, k) for k in ("method", "sender", "nonce")):
            parser.error("--method, --sender and --nonce require --engine placement")
        if args.engine == "cei":
            args.engine = "fixed"
        if args.engine in (None, "auto") and args.source.suffix == ".lean":
            try:
                approved = fixed_example(args.source)
            except ValueError as exc:
                parser.error(str(exc))
            args.engine = "fixed"
        if getattr(args, "qualify", False):
            if args.engine not in (None, "auto"):
                parser.error("--qualify requires an Auto contract")
            args.engine, args.gas = "auto", True
            args.cover = getattr(args, "cover", True)
        if getattr(args, "cover", None) is not None and args.engine not in (None, "auto"):
            if args.cover is not True:
                parser.error("--paths requires an Auto contract")
            if args.engine not in ("market", "three-pool-linked", "market-factory"):
                parser.error("--cover requires an Auto contract, market, market-factory or three-pool-linked")
        if args.closed_peers and args.engine != "fixed":
            parser.error("--closed-peers requires Fixed")
        if args.guarded and args.engine not in (None, "auto", "fixed"):
            parser.error("--guarded requires Fixed or a source account book")
        if args.guarded and (getattr(args, "direct_entry", False) or getattr(args, "optimize", False)):
            parser.error("--guarded cannot be combined with --direct-entry or --optimize")
    if args.command == "explain" and getattr(args, "trust", None) and args.engine not in ("market", "market-factory"):
        parser.error("explain --trust native requires --engine market or market-factory")
    if getattr(args, "rules", None) is not None:
        if len(args.rules) != 1:
            parser.error("specify --rules only once")
        args.rules = args.rules[0]
    if getattr(args, "replay", None) is not None and args.engine not in ("market", "market-slices", "three-pool-linked"):
        parser.error("--replay requires --engine market, market-slices or three-pool-linked")
    if getattr(args, "requests", None) is not None:
        if args.engine == "fixed":
            if not getattr(args, "gas", False):
                parser.error("--requests requires --gas for --engine fixed")
            if args.trust != "native":
                parser.error("--requests requires --trust native for --engine fixed")
        elif args.engine == "market":
            if not getattr(args, "replay", None):
                parser.error("--requests requires --replay DIR for --engine market")
        elif args.engine == "market-factory":
            if getattr(args, "history", None):
                parser.error("choose either --history or --requests")
        elif args.engine != "three-pool-linked":
            parser.error("--requests requires --engine three-pool-linked, market, market-factory or fixed")
    if getattr(args, "compare", False) and (args.engine not in ("market", "market-slices") or not getattr(args, "replay", None)):
        parser.error("--compare requires market or market-slices with --replay DIR")
    if getattr(args, "history", None) is not None and args.engine not in ("market-slices", "market-factory"):
        parser.error("--history requires --engine market-slices or market-factory")
    if getattr(args, "gas", False) and args.engine not in ("three-pool-linked", "fixed", "auto"):
        parser.error("--gas requires --engine three-pool-linked, --engine fixed or --engine auto")
    if getattr(args, "call_history", None) is not None:
        if args.engine not in (None, "auto", "fixed"):
            parser.error("--call-history requires Fixed or a source account book")
        if args.engine != "fixed" and (args.guarded or getattr(args, "gas", False)):
            parser.error("source account book --call-history requires automatic entry without --gas")
        if args.call_weight:
            parser.error("choose either --call-weight or --call-history")
    if getattr(args, "optimize", False):
        if args.engine != "fixed":
            parser.error("--optimize requires --engine fixed")
        for hint in ("direct-entry", "compact-indexed", "compact-debits", "compact-pairs", "mixed-jumps",
                     "fuse-widths", "share-payments", "place-methods"):
            if getattr(args, hint.replace("-", "_")):
                parser.error(f"--optimize cannot be combined with --{hint}")
    if getattr(args, "place_methods", False) and args.engine != "fixed":
        parser.error("--place-methods requires --engine fixed")
    if getattr(args, "compact_pairs", False) and args.engine != "fixed":
        parser.error("--compact-pairs requires --engine fixed")
    if getattr(args, "skip_unlimited", False) and args.engine != "fixed":
        parser.error("--skip-unlimited requires --engine fixed")
    if getattr(args, "compact_indexed", False) and args.engine != "fixed":
        parser.error("--compact-indexed requires --engine fixed")
    if getattr(args, "share_payments", False) and args.engine != "fixed":
        parser.error("--share-payments requires --engine fixed")
    if getattr(args, "fuse_widths", False) and args.engine != "fixed":
        parser.error("--fuse-widths requires --engine fixed")
    if getattr(args, "compact_debits", False) and args.engine != "fixed":
        parser.error("--compact-debits requires --engine fixed")
    if getattr(args, "mixed_jumps", False) and args.engine != "fixed":
        parser.error("--mixed-jumps requires --engine fixed")
    if getattr(args, "direct_entry", False):
        if args.engine != "fixed":
            parser.error("--direct-entry requires --engine fixed")
        if getattr(args, "gas", False):
            parser.error("--gas does not yet support --direct-entry")
    if getattr(args, "allow_constructor_suffix", False) and args.engine != "fixed":
        parser.error("--allow-constructor-suffix requires --engine fixed")
    if getattr(args, "zero_transfer_percent", 0):
        if args.engine != "fixed":
            parser.error("--zero-transfer-percent requires --engine fixed")
        if not 0 <= args.zero_transfer_percent <= 100:
            parser.error("--zero-transfer-percent must be between 0 and 100")
        if args.expected_calls is None and not args.call_weight and not args.call_history:
            parser.error("--zero-transfer-percent requires --expected-calls, --call-weight or --call-history")
    if getattr(args, "expected_calls", None) is not None and args.expected_calls < 0:
        parser.error("--expected-calls must be nonnegative")
    try:
        if args.command == "demo":
            if args.demo == "arbitrage":
                from check import check_axioms
                from verify_fixed import run
                run(ROOT, "build", "Hence.DSL.Examples.StableTriangle")
                report = run(ROOT, "env", "lean", "-DwarningAsError=true", "examples/pools/NoArbitrage.lean")
                check_axioms(report, ["Examples.NoArbitrage.roundTrip", "Examples.NoArbitrage.route"])
                print("Proved for the Stable model. If traders recover B and C after one or more swaps,")
                print("they lose at least one base unit of A in aggregate.")
                print(report, end="")
                return
            if args.demo == "incidents":
                import test_incidents
                return test_incidents.main(False, args.out, args.case)
            import test_exact_out
            return test_exact_out.main(False)
        if args.command == "certify":
            import fixed_certify
            import fixed_views
            from property_proof import ORDERS
            order = next((k for k in ORDERS if getattr(args, k) is not None), None)
            query = getattr(args, order) if order else None
            posts, sends = args.post, args.sends
            liquidity = ()
            if args.rules is not None:
                if posts or sends:
                    raise ValueError("--rules cannot be combined with --post or --sends")
                import fixed_rules
                rules = fixed_rules.read(args.rules)
                order, query, posts, sends = rules.order, rules.query, rules.posts, rules.sends
                if rules.tokens:
                    if args.token or args.distinct or args.product or args.funded or args.link_token:
                        raise ValueError("token roles in --rules cannot be combined with --token, "
                                         "--distinct, --product, --funded or --link-token")
                    args.token, args.distinct = rules.tokens, rules.distinct
                    args.product, args.funded = rules.products, rules.funded
                    liquidity = rules.liquidity
            return fixed_certify.certify(args.source, args.directory, query, order=order, posts=posts, sends=sends,
                                         trust=args.trust, link_token=args.link_token, funded=args.funded,
                                         tokens=args.token, products=args.product, distinct=args.distinct,
                                         liquidity=liquidity, creation=args.creation, runtime=args.runtime,
                                         pair_scope=args.pair_scope, guarded=not args.direct_entry,
                                         mixed_jumps=args.mixed_jumps, compact_debits=args.compact_debits,
                                         fuse_widths=args.fuse_widths, compact_indexed=args.compact_indexed,
                                         share_payments=args.share_payments,
                                         compact_pairs=args.compact_pairs, place_methods=args.place_methods,
                                         skip_unlimited=args.skip_unlimited, optimize=args.optimize,
                                         allow_constructor_suffix=args.allow_constructor_suffix,
                                         expected_calls=args.expected_calls,
                                         zero_transfer_percent=getattr(args, "zero_transfer_percent", 0),
                                         call_history=(fixed_views.call_rows(args.call_history)
                                                       if args.call_history else None),
                                         call_weights=method_weights(args.call_weight))
        if args.command == "link-token":
            from fixed_token_link import link
            return link(args.client, args.package, args.out, trust=args.trust, funded=args.funded,
                        creation=args.creation, runtime=args.runtime)
        if args.command == "link-roles":
            from fixed_roles import link
            if args.flow_rules and len(args.flow_rules) != 1:
                raise ValueError("specify --flow-rules only once")
            return link(args.client, args.package, args.peer, args.token, args.out,
                        trust=args.trust, accounts=args.account, products=args.product,
                        distinct=args.distinct, funded=args.funded, pair_scope=args.pair_scope,
                        peer_scope=args.peer_scope, flow_rules=args.flow_rules and args.flow_rules[0],
                        infer_flows=args.infer_flows)
        if args.command == "link":
            if args.peer_engine == "accounts":
                from fixed_accounts_link import link
            else:
                from fixed_link import link
            return link(args.client, args.package, args.peer, args.peer_package, args.out,
                        trust=args.trust)
        if args.command == "migrate-indexed":
            from indexed_migration import upgrade
            addresses, creation = migration_route(args)
            return upgrade(args.earlier, args.later, args.indexed_relation, args.capacity, args.new_capacity,
                           addresses, args.migration_code, args.out, trust=args.trust, check=args.check,
                           package=args.package, new_package=args.new_package,
                           migration_init=args.migration_init, migration_create=creation)
        if args.command == "upgrade":
            if args.engine == "fixed":
                if args.check:
                    raise ValueError("--check requires --engine auto")
                if args.funded:
                    raise ValueError("--funded requires --engine auto")
                if args.migration_reader:
                    raise ValueError("--migration-reader requires --engine auto")
                if args.migration_create is not None:
                    raise ValueError("--migration-create requires --engine auto")
                if args.migration_init is not None:
                    raise ValueError("--migration-init requires --engine auto")
                if args.migration_proxy is not None:
                    raise ValueError("--migration-proxy requires --engine auto")
                if args.migration_code is not None:
                    raise ValueError("--migration-code requires --engine auto")
                if args.migrate_layout:
                    raise ValueError("--migrate-layout requires --engine auto")
                from fixed_upgrade import upgrade
                return upgrade(args.earlier, args.first, args.later, args.second, args.out,
                               trust=args.trust, keep_abi=args.keep_abi, keep_behavior=args.keep_behavior,
                               pair_scope=args.pair_scope, proxy=args.proxy, proxy_init=args.proxy_init,
                               proxy_config=args.proxy_config)
            if args.proxy is not None or args.proxy_init is not None or args.proxy_config is not None:
                raise ValueError("--proxy, --proxy-config and --proxy-init require --engine fixed")
            if args.pair_scope is not None:
                raise ValueError("--pair-scope requires --engine fixed")
            from auto_upgrade import upgrade
            addresses, creation = migration_route(args)
            return upgrade(args.earlier, args.first, args.later, args.second, args.out,
                           trust=args.trust, keep_abi=args.keep_abi, keep_behavior=args.keep_behavior,
                           migrate_layout=args.migrate_layout, migration_code=args.migration_code,
                           migration_proxy=addresses, migration_init=args.migration_init, migration_create=creation,
                           migration_readers=args.migration_reader, funded=args.funded, check=args.check)
        if args.command == "prove":
            from property_proof import ORDERS, prove
            order = next((k for k in ORDERS if getattr(args, k) is not None), None)
            if args.book_requests is not None and (not args.conserves_supply or not args.package or args.trust != "native"):
                raise ValueError("prove --requests requires --conserves-supply --package and --trust native")
            if any(v is not None for v in (args.at, args.sender, args.nonce, args.peer_package)) and (
                    args.property is None or not args.package):
                raise ValueError("--at, --sender, --nonce and --peer-package require --property and --package")
            if args.property is not None:
                if args.assume or args.engine != "auto" or args.trust or args.capacity is not None:
                    raise ValueError("--property requires strict pure library replay without assumptions or capacity")
                import binary_property
                return binary_property.prove(args)
            if args.indexed_relation is not None:
                if args.assume or args.package or args.engine != "auto" or args.trust not in (None, "native"):
                    raise ValueError("--indexed-relation requires an Auto model without assumptions or package"
                                     " and supports strict or native replay")
                import indexed_relation
                return indexed_relation.prove(args.source.read_bytes(), args.indexed_relation, args.capacity,
                                              args.out, check=args.check, trust=args.trust)
            if args.capacity is not None:
                raise ValueError("--capacity requires --indexed-relation")
            if args.no_round_trip:
                if args.assume or args.trust or args.engine != "auto":
                    raise ValueError("--no-round-trip accepts only a pool source and optional --out, --check and --package")
                import pool_property
                return pool_property.prove(args.source.read_bytes(), args.out, args.package, check=args.check)
            if args.check and (args.engine != "auto" or not (order or args.nondecreasing_ratio or args.conserves_supply)):
                raise ValueError("prove --check supports Auto --constant, --nondecreasing, "
                                 "--nonincreasing, --nondecreasing-ratio, --conserves-supply, --property "
                                 "and --indexed-relation, or Stable --no-round-trip")
            if args.nondecreasing_ratio:
                if args.assume or args.engine != "auto":
                    raise ValueError("--nondecreasing-ratio requires Auto without assumptions")
                import ratio_property
                return ratio_property.prove(args.source.read_bytes(), *args.nondecreasing_ratio,
                                            args.out, args.package, trust=args.trust, check=args.check)
            if args.conserves_supply:
                if args.assume or args.engine != "auto" or (args.trust and not args.package):
                    raise ValueError("--conserves-supply requires an account book and uses --trust only with --package")
                import book_property
                return book_property.prove(args.source.read_bytes(), args.out, args.package, args.trust,
                                           check=args.check, requests=args.book_requests)
            if args.relation is not None:
                if args.package or args.assume or args.engine != "auto":
                    raise ValueError("--relation uses the local Lean model alone, without --package, --assume or --engine fixed")
                import checked_relation
                return checked_relation.prove(args.source, args.relation, args.out, args.trust)
            if args.bound is not None:
                if args.engine != "fixed":
                    raise ValueError("--bound requires --engine fixed")
                import fixed_assumed
                return fixed_assumed.prove(args.source, args.bound, args.assume,
                                           args.out, args.package, trust=args.trust)
            if args.assume:
                raise ValueError("--assume requires --bound")
            if args.rules is not None:
                if args.engine != "fixed":
                    raise ValueError("--rules requires --engine fixed")
                import fixed_rules
                return fixed_rules.prove(args.source, fixed_rules.read(args.rules), args.out, args.package, args.trust)
            if args.sends is not None:
                if args.engine != "fixed":
                    raise ValueError("--sends requires --engine fixed")
                import fixed_post
                return fixed_post.prove(args.source, *args.sends, args.out, args.package, trust=args.trust, sends=True)
            if args.post is not None:
                if args.engine != "fixed":
                    raise ValueError("--post requires --engine fixed")
                import fixed_post
                return fixed_post.prove(args.source, *args.post, args.out, args.package, trust=args.trust)
            try:
                if args.engine == "fixed":
                    from fixed_property import prove as prove_fixed
                    return prove_fixed(args.source, getattr(args, order), args.out, args.package,
                                       trust=args.trust, order=order)
                return prove(args.source.read_bytes(), getattr(args, order).encode(), args.out, args.package,
                             trust=args.trust, order=order, check=args.check)
            except SystemExit as exc:
                if "omega could not prove" in str(exc):
                    parser.exit(1, "hence: search did not establish the property. No counterexample was verified.\n"
                                + str(exc))
                raise
        if args.command == "verify" and args.engine is None and all((args.package / f).is_file() for f in ("ir.json", "hints.json")):
            # The files choose only this message, never a check.
            raise ValueError("this looks like a package of the Core engine. Pass --engine core")
        if args.engine in PROTOCOLS:
            from protocol_package import perform as protocol
            return protocol(args)
        if args.engine in ("bundle", "project"):
            # Manifest-relative runtime and creation paths belong to the input.
            perform(args, args.source.absolute())
        else:
            # Pin one exact byte string for both discovery and proof replay.
            with TemporaryDirectory() as tmp:
                source = Path(tmp) / args.source.name
                source.write_bytes(approved if approved is not None else args.source.read_bytes())
                perform(args, source)
    except (OSError, ValueError, RuntimeError, subprocess.CalledProcessError, ModuleNotFoundError) as exc:
        parser.exit(1, f"hence: {exc}\n")


if __name__ == "__main__":
    main()

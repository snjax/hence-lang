"""Build and verify one Fixed client with one or more local token images."""
from lake_build import ReplayPool
from dataclasses import dataclass, field
from hashlib import sha256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import auto_trust
import fixed_pair_link as link
import fixed_pair_scope
import fixed_project_history
import fixed_project_replay
import fixed_rules
import fixed_views as views
from verify import unique
from verify_pair_bundle import compare


@dataclass
class Project:
    paths: list
    indices: list
    rules: fixed_rules.Rules
    requests: list | None
    peer_requests: list | None
    profiles: dict
    checks: dict
    history: fixed_project_history.Workload | fixed_project_replay.InputReplay | None = None
    guided: bool = False
    automatic: bool = False
    proposal: views.Proposal | None = field(default=None, compare=False, repr=False)

    @property
    def roles(self):
        return dict(zip(self.rules.tokens, (f"provider{i}" for i in self.indices), strict=True))


def profiles(spec, *, base=Path()):
    """Only compiler hints belong here. The caller chooses the proof policy."""
    if not isinstance(spec, dict) or spec.keys() - {"client", "providers"}:
        raise ValueError("optimization accepts client and providers profiles")
    result = {}
    for key, hints in spec.items():
        fields = {"expectedCalls", "callWeights", "callHistory", "mixedJumps", "placeMethods", "minimaxDispatch",
                  "priceHeaders", "skipUnlimited"}
        if key == "client":
            fields.update(("sharePayments", "shareReads", "retireFormula", "borrowTargets", "compactSequences", "guardArgs", "sizedEntry"))
        if key == "providers":
            fields.update(("directEntry", "zeroTransferPercent", "compactDebits", "fuseWidths", "compactIndexed",
                           "compactPairs", "placeGetters", "earlyTopic", "sizeKeys", "packedEntry", "stackWindows"))
        if not isinstance(hints, dict) or hints.keys() - fields:
            raise ValueError(f"unsupported {key} optimization")
        options = {}
        for flag, arg in (("placeMethods", "place_methods"), ("mixedJumps", "mixed_jumps"),
                          ("sizeKeys", "size_keys"), ("packedEntry", "packed_entry"), ("stackWindows", "stack_windows"),
                          ("sizedEntry", "sized_entry"),
                          ("skipUnlimited", "skip_unlimited"),
                          ("compactDebits", "compact_debits"), ("placeGetters", "place_getters"),
                          ("compactIndexed", "compact_indexed"), ("fuseWidths", "fuse_widths"),
                          ("borrowTargets", "borrow_targets"), ("minimaxDispatch", "minimax_dispatch"),
                          ("priceHeaders", "price_headers"), ("guardArgs", "guard_args"),
                          ("compactSequences", "compact_sequences"), ("earlyTopic", "early_topic"),
                          ("shareReads", "share_reads"), ("retireFormula", "retire_formula"),
                          ("sharePayments", "share_payments"), ("compactPairs", "compact_pairs"), ("directEntry", "guarded")):
            if flag in hints:
                if type(hints[flag]) is not bool:
                    raise ValueError(f"{flag} must be boolean")
                options[arg] = not hints[flag] if flag == "directEntry" else hints[flag]
        if options.get("stack_windows") and options.get("guarded", True):
            raise ValueError("stackWindows requires directEntry")
        if options.get("packed_entry") and options.get("guarded", True):
            raise ValueError("packedEntry requires directEntry")
        if options.get("early_topic") and not options.get("compact_indexed"):
            raise ValueError("earlyTopic requires compactIndexed")
        if "expectedCalls" in hints:
            count = hints["expectedCalls"]
            if type(count) is not int or count < 0:
                raise ValueError("expectedCalls must be a natural number")
            options["expected_calls"] = count
        if "callHistory" in hints:
            if "callWeights" in hints:
                raise ValueError("choose either callWeights or callHistory")
            path = hints["callHistory"]
            if not isinstance(path, str) or not path.strip():
                raise ValueError("callHistory requires a request file name")
            options["call_history"] = views.call_counts(base / path)
        if "callWeights" in hints:
            from hence_alpha import method_weights
            weights = hints["callWeights"]
            if not isinstance(weights, dict) or not weights or any(type(n) is not int for n in weights.values()):
                raise ValueError("callWeights requires a nonempty object with natural number values")
            options["call_weights"] = method_weights([f"{name}={value}" for name, value in weights.items()])
        if "zeroTransferPercent" in hints:
            pct = hints["zeroTransferPercent"]
            forecast = {"expectedCalls", "callWeights", "callHistory"} & hints.keys()
            if type(pct) is not int or not 0 <= pct <= 100 or not forecast:
                raise ValueError("zeroTransferPercent requires 0..100 and expectedCalls, callWeights or callHistory")
            options["zero_transfer_percent"] = pct
        result[key] = options
    return result


def automatic_profiles(guided, *, minimax=False, compact=False, entry=False, guard=False,
                       memory=False, packed=False, stack=False, sized=False, latest=False,
                       cost=False, paired_client=False):
    """Use the linked layout search without asking the author to pick EVM encodings.

    Only local, certified pair providers can omit the entry guard. A client can
    have outbound calls even if the recorded workload never reached one.
    """
    latest = latest or cost
    sized = sized or latest
    stack = stack or sized
    packed = packed or stack
    memory = memory or packed
    guard = guard or memory
    entry = entry or guard
    common = dict(mixed_jumps=True, place_methods=True)
    if latest:
        common.update(invert_max=True, early_allowance=True)
    if entry:
        common["price_headers"] = True
    if not guided:
        common["expected_calls"] = 0
    client = dict(**common, share_payments=True, share_reads=True, retire_formula=True, borrow_targets=True)
    if sized:
        client["sized_entry"] = True
    if guard:
        client["guard_args"] = True
    if compact or entry:
        client["compact_sequences"] = True
    # Budgeted projects retain the same checked alternatives, but rank by
    # deployment plus weighted calls without first minimizing worst routing gas.
    if minimax or entry:
        client["minimax_dispatch"] = not cost
    if latest and paired_client:
        # Pair operations can share debit checks, ABI guards and log tails
        # even in a client that also calls other contracts. Keep its guard.
        client.update(compact_debits=True, compact_indexed=True, fuse_widths=True,
                      size_keys=True, early_topic=True)
        if cost:
            client["stack_windows"] = True
    providers = dict(**common, guarded=False, compact_debits=True, fuse_widths=True,
                     compact_indexed=True, compact_pairs=True, place_getters=True)
    if entry:
        providers["early_topic"] = True
    if memory:
        providers["size_keys"] = True
    if packed:
        providers["packed_entry"] = True
    if stack:
        providers["stack_windows"] = True
    return dict(client=client, providers=providers)


def read(source):
    spec = json.loads(source.read_text(), object_pairs_hook=unique)
    required = {"client", "providers", "rules"}
    if (not isinstance(spec, dict) or not required <= spec.keys() or
            spec.keys() - required - {"clientScope", "peerScope", "optimization", "checks", "history", "expectedCalls"}):
        raise ValueError("project needs client, providers, rules and optionally clientScope, peerScope, optimization, expectedCalls, checks, history")
    cost = spec.get("optimization") == "auto-cost"
    if not cost and "expectedCalls" in spec:
        raise ValueError("top-level expectedCalls requires optimization=auto-cost")

    def path(name):
        if not isinstance(name, str) or not name.strip():
            raise ValueError("expected a project file name")
        return (source.parent / name).absolute()

    def scope(key, obj):
        return fixed_pair_scope.read_link(path(obj[key])) if key in obj else None

    proposal = None
    if isinstance(spec["rules"], dict):
        if spec["rules"].keys() != {"infer"} or spec["rules"]["infer"] is not True:
            raise ValueError("rules must be a file or an object with infer=true")
        from fixed_infer_flows import prepare
        rules, proposal = prepare(path(spec["client"]))
    else:
        rules = link.read_rules(path(spec["rules"]))
    providers = spec["providers"]
    if isinstance(providers, str):
        providers = dict.fromkeys(rules.tokens, providers)
    if not isinstance(providers, dict) or providers.keys() != set(rules.tokens):
        raise ValueError("providers must cover exactly the declared token roles")
    paths, indices = [path(spec["client"])], []
    for field in rules.tokens:
        file = path(providers[field])
        if file not in paths[1:]:
            paths.append(file)
        indices.append(paths.index(file, 1))
    primary = dict(rules=rules, requests=scope("clientScope", spec), peer_requests=scope("peerScope", spec))
    checks = {}
    if "checks" in spec:
        if not isinstance(spec["checks"], dict) or not spec["checks"]:
            raise ValueError("checks must be a nonempty object")
        for name, override in spec["checks"].items():
            if not re.fullmatch(r"[a-z][a-z0-9_-]{0,62}", name):
                raise ValueError("use a lower-case name for each check")
            if not isinstance(override, dict) or not override or override.keys() - {"rules", "clientScope", "peerScope"}:
                raise ValueError("each check may override rules, clientScope or peerScope")
            option = primary.copy()
            if "rules" in override:
                option["rules"] = link.read_rules(path(override["rules"]), rules.tokens)
            for key, arg in (("clientScope", "requests"), ("peerScope", "peer_requests")):
                if key in override:
                    option[arg] = scope(key, override)
            if any(same_obligations(option, other) for other in (primary, *checks.values())):
                raise ValueError("duplicate set of proof obligations")
            checks[name] = option
    minimax = spec.get("optimization") == "auto-minimax"
    compact = spec.get("optimization") == "auto-compact"
    entry = spec.get("optimization") == "auto-entry"
    latest = cost or spec.get("optimization") == "auto-latest"
    sized = latest or spec.get("optimization") == "auto-sized"
    stack = sized or spec.get("optimization") == "auto-stack"
    packed = stack or spec.get("optimization") == "auto-packed"
    memory = packed or spec.get("optimization") == "auto-memory"
    guard = memory or spec.get("optimization") == "auto-guard"
    auto = guard or entry or minimax or compact or spec.get("optimization") == "auto"
    hints = {} if auto else profiles(spec.get("optimization", {}), base=source.parent)
    if "skip_unlimited" in hints.get("client", {}) and not views.pair_layout(paths[0].read_text()):
        raise ValueError("client.skipUnlimited requires pair storage")
    history, guided = None, False
    if isinstance(spec.get("history"), dict) and "inputs" in spec["history"]:
        h = spec["history"]
        if h.keys() != {"file", "clientRole", "inputs"} or h["inputs"] is not True:
            raise ValueError("project inputs require only file, clientRole and inputs=true")
        history = fixed_project_replay.InputReplay(path(h["file"]), h["clientRole"], rules.tokens, indices)
    elif "history" in spec:
        h = spec["history"]
        if (not isinstance(h, dict) or not {"file", "clientRole"} <= h.keys()
                or h.keys() - {"file", "clientRole", "optimize", "replay"} or type(h.get("optimize", False)) is not bool):
            raise ValueError("history requires file, clientRole and optionally optimize, replay")
        guided = h.get("optimize", auto)
        if guided and any(opt.keys() & {"expected_calls", "call_weights", "call_history", "zero_transfer_percent"}
                          for opt in hints.values()):
            raise ValueError("history optimization conflicts with explicit forecasts")
        history = fixed_project_history.read(path(h["file"]), h["clientRole"], rules.tokens, indices)
        if "replay" in h:
            entries = h["replay"]
            if not isinstance(entries, list) or not entries:
                raise ValueError("history.replay needs at least one gas table")
            for i, item in enumerate(entries):
                keys = {"gas", "column"} | ({"file"} if i else set())
                if not isinstance(item, dict) or item.keys() != keys:
                    raise ValueError("replay needs gas and column, plus file after the first trace")
                workload = (fixed_project_history.read(path(item["file"]), h["clientRole"], rules.tokens, indices)
                            if i else history)
                history.replays.append(fixed_project_replay.Replay(workload, path(item["gas"]), item["column"]))
        # Explicit domains are assertions. Never widen them from the trace.
        for key, client in (("peer_requests", False), ("requests", True)):
            if primary[key] is None and (not client or views.pair_layout(paths[0].read_text())):
                rows = history.scope(client)
                for option in (primary, *checks.values()):
                    if option[key] is None:
                        option[key] = rows
        seen = [primary]
        for option in checks.values():
            if any(same_obligations(option, other) for other in seen):
                raise ValueError("duplicate set of proof obligations after inferring history scope")
            seen.append(option)
    if auto:
        hints = automatic_profiles(guided, minimax=minimax, compact=compact, entry=entry, guard=guard,
                                   memory=memory, packed=packed, stack=stack, sized=sized, latest=latest,
                                   cost=cost, paired_client=latest and views.pair_layout(paths[0].read_text()))
        if "expectedCalls" in spec:
            budgets = spec["expectedCalls"]
            if not isinstance(budgets, dict) or not budgets or budgets.keys() - hints.keys():
                raise ValueError("expectedCalls needs client and/or providers counts per deployment")
            for role, count in budgets.items():
                if type(count) is not int or count < 0:
                    raise ValueError(f"expectedCalls.{role} must be a natural number")
                hints[role]["expected_calls"] = count
    return Project(paths, indices, profiles=hints, checks=checks, history=history, guided=guided,
                   automatic=auto, proposal=proposal, **primary)


def same_obligations(a, b):
    # Explicit keys prove an extra equality, even with identical probe bytes.
    return a == b and all(getattr(a[k], "allowances", None) == getattr(b[k], "allowances", None)
                          for k in ("requests", "peer_requests"))


def obligations(rules, requests, peer_requests):
    info = {"distinct": rules.distinct, "product": rules.products, "liquidity": rules.liquidity}
    if rules.complete_flows:
        info["flowCoverage"] = "all sequence methods"
        info["quoteCoverage"] = "all remote views"
        info["quote"] = rules.quotes
    for tag, rows in (("client", requests), ("peer", peer_requests)):
        info[tag + "ScopeRequests"] = len(rows or [])
        keys = getattr(rows, "allowances", None)
        if keys:
            info[tag + "Allowances"] = [[f"0x{x:040x}", f"0x{y:040x}"] for x, y in keys]
    return info


def certify(plan, items, trust, out):
    args = (items, plan.rules.tokens, plan.indices, trust, [])
    primary = dict(requests=plan.requests, peer_requests=plan.peer_requests, rules=plan.rules)
    diagnostics = plan.history.collect if isinstance(plan.history, fixed_project_replay.InputReplay) else None
    if plan.history:
        primary["observed"] = plan.history
    if plan.checks:
        variants = link.assemble_variants(*args, [primary, *(dict(opt, observed=primary.get("observed"))
                                                            for opt in plan.checks.values())])
        main, *reports = variants.check(diagnostics=diagnostics)
        auto_trust.publish(out / "Linked.lean", *main, announce=False)
        for name, result in zip(plan.checks, reports, strict=True):
            auto_trust.publish(out / "checks" / (name + ".lean"), *result, announce=False)
        return
    abi, expected, proof, binding, namespaces = link.assemble(*args, **primary)
    with TemporaryDirectory() as folder:
        report = auto_trust.check({"Certificate.lean": "import Expected\n" + proof, "abi.json": abi},
                                  Path(folder), expected, "import Expected\nimport Certificate\n" + binding,
                                  trust, namespaces, diagnostics=diagnostics)
    auto_trust.publish(out / "Linked.lean", expected + proof + binding, report, announce=False)


def generation_options(plan, i, forecasts):
    options = plan.profiles.get("providers" if i else "client", {}).copy()
    if plan.guided:
        # Override only the horizon. Preserve measured frequencies (including
        # misses), allowance histories and zero-value transfer estimates.
        budget = options.pop("expected_calls", None)

        def forecast(methods):
            n = plan.indices.count(i) if i else 1
            forecasts[i] = fixed_project_history.forecast(plan.history.requests[i], n, methods)
            if budget is not None:
                forecasts[i]["expected_calls"] = budget
            return forecasts[i]
        options["workload"] = forecast
        if options.get("invert_max") and options.get("compact_indexed"):
            options["allowance_history"] = ((target, *request) for target, request in
                                            zip(plan.history.targets[i], plan.history.requests[i], strict=True))
    return options


@dataclass
class Generated:
    items: list[tuple[str, str, dict]]
    forecasts: list[dict | None]


def generate_many(sources, trust, *, extra_modules=()):
    """Compile each distinct input once in this invocation, never from a candidate."""
    sources = list(sources)
    programs = [p for _, group in sources for p in group]
    views.build_modules(*views.MIXED, *extra_modules,
                        *(m for plan, _ in sources for m in link.dependencies(plan.rules)),
                        *(("IR.Auto.Batch.PairObserved",) if any(p.history for p, _ in sources) else ()),
                        *(("IR.Auto.Batch.ModelReplay", "IR.Auto.Batch.ProjectReceipts") if any(p.history and p.history.replays
                                                                for p, _ in sources) else ()),
                        *(("IR.Auto.Batch.ProjectExecution",) if any(isinstance(p.history, fixed_project_replay.InputReplay)
                                                                   for p, _ in sources) else ()),
                        *(m for p in programs for m in views.address_modules(p)),
                        *(m for p in programs for m in views.shared_modules(p)))

    def generate(plan, i, path, program):
        forecasts = {}
        options = generation_options(plan, i, forecasts)
        if i and plan.automatic:
            options["automatic_provider"] = True
        if i == 0 and plan.proposal is not None:
            options["proposal"] = plan.proposal
        files = views.generate_package("build", path, None, trust, program, mixed_built=True, **options)
        return (program, path.stem, files), forecasts.get(i)

    with ReplayPool(max_workers=views.workers()) as pool:
        jobs, groups = {}, []
        for plan, group in sources:
            pending = []
            for i, (path, program) in enumerate(zip(plan.paths, group, strict=True)):
                # The forecast is a function of the method table, these requests
                # and the number of deployments sharing this image.
                workload = ((plan.indices.count(i) if i else 1, tuple(plan.history.requests[i]),
                             tuple(plan.history.targets[i]))
                            if plan.guided else None)
                profile = plan.profiles.get("providers" if i else "client", {})
                key = (path.stem, program, json.dumps(profile, sort_keys=True), workload, bool(i and plan.automatic))
                if key not in jobs:
                    jobs[key] = pool.submit(generate, plan, i, path, program)
                pending.append(jobs[key])
            groups.append(pending)
        results = []
        for pending in groups:
            items, forecasts = zip(*(job.result() for job in pending), strict=True)
            results.append(Generated(list(items), list(forecasts)))
        return results


def compile_project(plan, programs, trust, out):
    generated, = generate_many([(plan, programs)], trust)
    deliver(plan, generated, trust, out)


def deliver(plan, generated, trust, out):
    items, forecasts = generated.items, generated.forecasts
    # Replay the joint theorem once. It contains constructor and runtime
    # obligations for each distinct image, including the client.
    certify(plan, items, trust, out)
    images = {}
    for i, (program, name, files) in enumerate(items):
        key = f"provider{i}" if i else "client"
        (out / key).mkdir()
        for filename in ("abi.json", "creation.hex", "runtime.hex", "assumptions.json"):
            if filename in files:
                (out / key / filename).write_text(files[filename])
        images[key] = {"contract": name, "sourceSHA256": sha256(program.encode()).hexdigest()}
        for part in ("creation", "runtime"):
            code = bytes.fromhex(files[part + ".hex"])
            images[key][part] = {"bytes": len(code), "sha256": sha256(code).hexdigest()}
    info = {"trust": trust or "kernel", "images": images, "roles": plan.roles,
            **obligations(plan.rules, plan.requests, plan.peer_requests)}
    if plan.checks:
        info["checks"] = {name: obligations(**opt) for name, opt in plan.checks.items()}
    if isinstance(plan.history, fixed_project_replay.InputReplay):
        scalar = not views.address_modules(items[0][0])
        plan.history.describe_scopes(info, scalar=scalar, requests=plan.requests, peer_requests=plan.peer_requests)
        for name, option in plan.checks.items():
            plan.history.describe_scopes(info["checks"][name], scalar=scalar,
                                         requests=option["requests"], peer_requests=option["peer_requests"])
    if plan.profiles:
        info["compilerOptions"] = plan.profiles
        if plan.automatic:
            from fixed_pair_certificate import direct
            for i, (_, _, files) in enumerate(items[1:], 1):
                if not direct(bytes.fromhex(files["runtime.hex"])):
                    opts = views.guarded_layout(plan.profiles["providers"])
                    info.setdefault("imageOptions", {})[f"provider{i}"] = opts
    if plan.history:
        info["history"] = plan.history.report()
        if plan.guided:
            if not all(forecasts):
                raise ValueError("history forecast unavailable for this backend")
            info["history"]["forecasts"] = dict(zip(images, forecasts, strict=True))
    (out / "project.json").write_text(json.dumps(info, indent=2, sort_keys=True) + "\n")


def run(action, source, directory, trust):
    plan = read(source)
    for path in plan.paths:
        views.validate("explain", path, None, trust)
    programs = [path.read_text() for path in plan.paths]
    if (plan.requests or any(o["requests"] for o in plan.checks.values())) and not views.address_modules(programs[0]):
        raise ValueError("clientScope requires a pair-table client")
    if action == "explain":
        print("Client", plan.paths[0].name)
        if plan.rules.complete_flows:
            print("Inferred rules", json.dumps(obligations(plan.rules, plan.requests, plan.peer_requests),
                                               sort_keys=True))
        for field, i in zip(plan.rules.tokens, plan.indices, strict=True):
            print(f"{field} -> provider{i} ({plan.paths[i].name})")
        if isinstance(plan.history, fixed_project_replay.InputReplay):
            client = "execution" if views.address_modules(programs[0]) else "scalar"
            print("Pair scopes, client and providers", len(plan.requests or []) or client,
                  len(plan.peer_requests or []) or "execution")
        else:
            print("Pair scope requests, client and providers", len(plan.requests or []), len(plan.peer_requests or []))
        if plan.profiles:
            print("Compiler options", json.dumps(plan.profiles, sort_keys=True))
        if plan.history:
            print("Recorded workload", json.dumps(plan.history.report(), sort_keys=True))
            print("Use for optimization", plan.guided)
        for name, option in plan.checks.items():
            print("Additional check", name, json.dumps(obligations(**option), sort_keys=True))
        print("Plan only. No bytecode or theorem checked.")
        return
    if action not in ("build", "verify"):
        raise ValueError("unknown project action")
    if action == "build":
        if directory.exists() or directory.is_symlink():
            raise FileExistsError("project output must not exist")
        directory.parent.mkdir(parents=True, exist_ok=True)
    elif directory.is_symlink() or not directory.is_dir():
        raise ValueError("expected a project directory")
    with TemporaryDirectory(dir=directory.parent if action == "build" else None) as tmp:
        out = Path(tmp) / "project"
        compile_project(plan, programs, trust, out)
        if action == "build":
            out.rename(directory)
        else:
            compare(out, directory)
    print(f"Verified joint delivery for {len(plan.paths)} images and {len(plan.indices)} provider roles.")
    print("Fresh deployments require successful constructors, distinct roles, external creators "
          "and matching DSL targets.")
    print("ProjectSymbolic.Automatic checks arbitrary direct zero-value calls with keep=true and no fee "
          "settlement. It derives the allowance keys and proves DSL projections or a storage-slot "
          "collision between distinct pairs at one address.")
    if plan.checks:
        print("Additional independent checks", ", ".join(plan.checks))
    if plan.history and plan.history.replays:
        print("ProjectSymbolic.AutomaticAfter applies the same direct-call guarantee from each "
              "verified client deployment, retaining provider setup balances and allowance keys.")
        for i, r in enumerate(plan.history.replays):
            if isinstance(r, fixed_project_replay.InputReplay):
                info = r.report()
                print(f"Trace {i}: computed and checked {len(r.steps)} receipts, {info['nested']} children, "
                      f"{info['gasUsed']} gas, including deployments.")
                for image, domain in info["scopes"].items():
                    print(f"{image} observed {len(domain['allowances'])} allowance keys "
                          f"across {domain['requests']} requests.")
                continue
            print(f"Trace {i}: checked {len(r.steps)} receipts, {r.workload.nested} children, "
                  f"{sum(r.used)} gas, including deployments.")
        print("Admission, key separation and exact gas checked for these traces. "
              "See Linked.lean for the general premises.")
    else:
        print("Receipts may revert. No gas guarantee. See Linked.lean for the exact premises.")

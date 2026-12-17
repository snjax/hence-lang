"""Build a Fixed package and separately audited consequences of the same bytecode."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import auto_trust
import fixed_funding as fuel
import fixed_property as prop
import fixed_post as post
import fixed_roles as roles
import fixed_token_link as token
import fixed_views as views


def extension(name, imports, spec, proof, binding, files, trust, scope):
    # The proposition imports the base specification, only the proof imports
    # the checked bytecode certificate. Audit each final request in isolation.
    expected = imports + "import Expected\n" + spec
    cert = f"import {name}Expected\nimport Certificate\n" + proof
    request = f"import {name}Expected\nimport {name}Certificate\n" + binding
    request, audit = auto_trust.instrument(request, trust, ("FixedRequest", scope))
    # Also emit a self-contained source equivalent to the module sequence.
    extra, body = views.certificate_parts(files["Certificate.lean"])
    source = imports + extra + files["Expected.lean"] + spec + body + proof + binding
    return (name, expected, cert, request, audit), source


def certify(source, directory, query, *, order="nondecreasing", trust=None, link_token=False, funded=False,
            creation=None, runtime=None, posts=(), sends=(), expected_calls=None, call_weights=None,
            tokens=(), products=(), distinct=(), liquidity=(), allow_constructor_suffix=False, pair_scope=None,
            zero_transfer_percent=0, guarded=True, mixed_jumps=False, compact_debits=False,
            fuse_widths=False, compact_indexed=False, share_payments=False, compact_pairs=False, place_methods=False, call_history=None,
            skip_unlimited=False, invert_max=False, optimize=False):
    views.validate("build", source, directory, trust)
    if directory.is_symlink() or directory.exists():
        raise FileExistsError(directory)
    require_guard = bool(link_token or tokens or pair_scope is None)
    if not guarded and require_guard:
        raise ValueError("--direct-entry requires --pair-scope without --token or --link-token")
    if link_token and tokens:
        raise ValueError("choose either --link-token or --token FIELD")
    if liquidity and not tokens:
        raise ValueError("liquidity requires token fields")
    if (products or distinct) and not tokens:
        raise ValueError("--product and --distinct require --token FIELD")
    if funded and not (link_token or tokens):
        raise ValueError("--funded requires --link-token or --token FIELD")
    if (creation or runtime) and not link_token:
        raise ValueError("--creation and --runtime require --link-token")
    if tokens:
        roles.validate(tokens, distinct, products=products, liquidity=liquidity, token_only=True)
    program = source.read_text()
    paired = views.pair_layout(program)
    if paired and (link_token or query is not None or posts or sends):
        raise ValueError("pair storage supports certify with --token, --distinct, --product, liquidity, --funded and/or --pair-scope")
    requests = None
    if pair_scope is not None:
        import fixed_pair_scope
        if not paired:
            raise ValueError("--pair-scope requires a Nat[address,address] field")
        requests = fixed_pair_scope.read(pair_scope)
    if query is None and pair_scope is None and not (posts or sends or link_token or tokens):
        raise ValueError("certify needs a measure, --post, --sends, --link-token or --token FIELD or --pair-scope")
    modules = ["IR.Auto.Batch.PairScope"] if pair_scope is not None else []
    if query is not None:
        prop.observable(query)
        prop.direction(order)
        modules.extend([*prop.MODEL, prop.LINK, "IR.Auto.Batch.PeerProperty"])
    if posts:
        for method, expr in posts:
            post.inputs(method, expr)
        modules.extend([*post.MODEL, post.LINK])
    if sends:
        for method, expr in sends:
            post.inputs(method, expr, sends=True)
        modules.extend([*post.SENDS_MODEL, post.SENDS_LINK])
    if link_token or tokens:
        init = token.literal(creation or token.DEFAULT / "token.creation.hex")
        peer = token.literal(runtime or token.DEFAULT / "token.runtime.hex")
        if tokens:
            if paired:
                import fixed_pair_roles
                modules.extend(fixed_pair_roles.modules(distinct, products, liquidity, funded=funded))
            else:
                modules.extend(roles.modules((), products, distinct, funded=funded, liquidity=liquidity))
        else:
            token_modules = token.MODULES + (fuel.MODULES if funded else ())
            modules.extend(token_modules)
        if sends:
            modules.extend((post.TOKEN_SENDS, *token.MODULES))
    views.build_modules(*views.MIXED, *modules, *views.shared_modules(program), *views.address_modules(program))
    proposal = None
    if products or liquidity:
        from fixed_rule_probe import RuleProbe
        proposal = RuleProbe(tokens, products, liquidity)
    # Published extensions and historical release inventories pin the exact
    # inlined statement, including its occurrences inside each proof source.
    files = views.generate_package("build", source, directory, trust, program, mixed_built=True,
                                   inline_images=True, proposal=proposal,
                                   expected_calls=expected_calls, call_weights=call_weights,
                                   zero_transfer_percent=zero_transfer_percent, guarded=guarded,
                                   mixed_jumps=mixed_jumps, compact_debits=compact_debits,
                                   share_payments=share_payments, fuse_widths=fuse_widths, compact_indexed=compact_indexed,
                                   compact_pairs=compact_pairs, place_methods=place_methods, skip_unlimited=skip_unlimited,
                                   call_history=call_history, invert_max=invert_max, optimize=optimize,
                                   require_guard=require_guard,
                                   allow_constructor_suffix=allow_constructor_suffix)
    jobs = []
    if pair_scope is not None and not tokens:
        parts = fixed_pair_scope.obligation(source.stem, files, trust, requests, allow_constructor_suffix,
                                            source=program)
        jobs.append(extension("PairScope", *parts, files, trust, "ScopeProof"))
    if query is not None:
        parts = prop.obligation(source, query, order, trust, files, delivery="PropertyDelivery")
        jobs.append(extension("Property", *parts, files, trust, "FixedModel"))
    for i, (method, expr) in enumerate(posts, 1):
        parts = post.obligation(source, method, expr, trust, files, delivery="PostDelivery")
        jobs.append(extension(f"Post{i}", *parts, files, trust, "FixedModel"))
    for i, (method, expr) in enumerate(sends, 1):
        parts = post.obligation(source, method, expr, trust, files, delivery="SendDelivery", sends=True,
                                token_image=(init, peer) if link_token or tokens else None)
        jobs.append(extension(f"Sends{i}", *parts, files, trust, "FixedModel"))
    if link_token or tokens:
        if "assumptions.json" not in files:
            raise ValueError("token link requires a Fixed client with external requests")
        if link_token:
            token.require_acknowledgements(files)
        table = fuel.proposal(program, source.stem, files) if funded else None
    if tokens:
        if paired:
            if json.loads(files["assumptions.json"])["profile"] != "abi-only":
                raise ValueError("token link requires a Fixed client with external requests")
            parts = fixed_pair_roles.obligation(source.stem, files, trust, tokens, (init, peer),
                                                allow_constructor_suffix, requests=requests, distinct=distinct,
                                                products=products, liquidity=liquidity, table=table)
        else:
            parts = roles.obligation((program, source.stem, files), tokens, (init, peer), trust,
                                     products=products, distinct=distinct, table=table, liquidity=liquidity)
        jobs.append(extension("RoleLink", *parts, files, trust, "RoleLink"))
    if link_token:
        boot, code = (list(bytes.fromhex(files[k+".hex"])) for k in ("creation", "runtime"))
        parts = token.obligation("_root_." + source.stem, boot, code, init, peer, trust,
                                 source=program, scope="FixedRequest", delivery="TokenDelivery", table=table,
                                 grouped=fuel.grouped_reads(files), address=bool(views.address_modules(program)))
        imports = "".join(f"import FormalEVM.{m}\n" for m in token_modules)
        jobs.append(extension("TokenLink", imports, *parts, files, trust, "TokenLink"))
    with TemporaryDirectory() as workspace:
        report = auto_trust.check(files, Path(workspace), files["Expected.lean"], files["Request.lean"],
                                  trust, ("FixedRequest",), extensions=[job for job, _ in jobs])
    # Rename a complete sibling tree only after all proof and audit checks succeeded.
    directory.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=directory.parent) as tmp:
        stage = Path(tmp) / "release"
        views.finish("build", source, stage / "package", trust, files, report)
        for (name, _, _, _, audit), proof in jobs:
            auto_trust.publish(stage / f"{name}.lean", proof, audit.report if audit else None, announce=False)
        if directory.exists() or directory.is_symlink():
            raise FileExistsError(directory)
        stage.rename(directory)
    qualifier = "supported " if "assumptions.json" in files else ""
    print(f"Certified {source.stem} in {directory} for {qualifier}direct histories from successful creation.")
    if pair_scope is not None:
        claim = "RoleLink" if tokens else "PairScope"
        print(f"{claim}.lean covers key separation for all sequences using only the pairs "
              f"inferred from {len(requests)} requests.")
    if query is not None:
        print(f"Every DSL transition from an invariant state {prop.ORDERS[order]} {query}.")
    for i, (method, expr) in enumerate(posts, 1):
        print(f"Post{i}.lean proves {expr} on successful calls to {method}.")
    for i, (method, expr) in enumerate(sends, 1):
        print(f"Sends{i}.lean proves ordered calls with true ABI replies for {method} on success: {expr}.")
    if tokens:
        roles.announce(tokens, products, distinct, table, tokens=tokens, liquidity=liquidity)
    if link_token:
        token.announce()
        fuel.announce(table)

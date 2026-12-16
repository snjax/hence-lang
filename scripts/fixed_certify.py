"""Build a Fixed package and separately audited consequences of the same bytecode."""
from pathlib import Path
from tempfile import TemporaryDirectory

import auto_trust
import fixed_funding as fuel
import fixed_property as prop
import fixed_post as post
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
    source = (imports + files["Expected.lean"] + spec +
              files["Certificate.lean"].removeprefix("import Expected\n") + proof + binding)
    return (name, expected, cert, request, audit), source


def certify(source, directory, query, *, order="nondecreasing", trust=None, link_token=False, funded=False,
            creation=None, runtime=None, posts=(), sends=(), expected_calls=None, call_weights=None):
    views.validate("build", source, directory, trust)
    if directory.is_symlink() or directory.exists():
        raise FileExistsError(directory)
    if funded and not link_token:
        raise ValueError("--funded requires --link-token")
    if (creation or runtime) and not link_token:
        raise ValueError("--creation and --runtime require --link-token")
    if query is None and not posts and not sends and not link_token:
        raise ValueError("certify needs a measure, --post, --sends or --link-token")
    modules = []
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
    if link_token:
        init = token.literal(creation or token.DEFAULT / "token.creation.hex")
        peer = token.literal(runtime or token.DEFAULT / "token.runtime.hex")
        token_modules = token.MODULES + (fuel.MODULES if funded else ())
        modules.extend(token_modules)
        if sends:
            modules.append(post.TOKEN_SENDS)
    program = source.read_text()
    views.build_modules(*views.MIXED, *modules, *views.shared_modules(program))
    files = views.generate_package("build", source, directory, trust, program, mixed_built=True,
                                   expected_calls=expected_calls, call_weights=call_weights)
    jobs = []
    if query is not None:
        parts = prop.obligation(source, query, order, trust, files, delivery="PropertyDelivery")
        jobs.append(extension("Property", *parts, files, trust, "FixedModel"))
    for i, (method, expr) in enumerate(posts, 1):
        parts = post.obligation(source, method, expr, trust, files, delivery="PostDelivery")
        jobs.append(extension(f"Post{i}", *parts, files, trust, "FixedModel"))
    for i, (method, expr) in enumerate(sends, 1):
        parts = post.obligation(source, method, expr, trust, files, delivery="SendDelivery", sends=True,
                                token_image=(init, peer) if link_token else None)
        jobs.append(extension(f"Sends{i}", *parts, files, trust, "FixedModel"))
    if link_token:
        if "assumptions.json" not in files:
            raise ValueError("token link requires a Fixed client with external requests")
        token.require_acknowledgements(files)
        boot, code = (list(bytes.fromhex(files[k+".hex"])) for k in ("creation", "runtime"))
        table = fuel.proposal(program, source.stem, files) if funded else None
        parts = token.obligation("_root_." + source.stem, boot, code, init, peer, trust,
                                 scope="FixedRequest", delivery="TokenDelivery", table=table,
                                 grouped=fuel.grouped_reads(files))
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
    if query is not None:
        print(f"Every DSL transition from an invariant state {prop.ORDERS[order]} {query}.")
    for i, (method, expr) in enumerate(posts, 1):
        print(f"Post{i}.lean proves {expr} on successful calls to {method}.")
    for i, (method, expr) in enumerate(sends, 1):
        print(f"Sends{i}.lean proves ordered calls with true ABI replies for {method} on success: {expr}.")
    if link_token:
        token.announce()
        fuel.announce(table)

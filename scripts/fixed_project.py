"""Build and verify one Fixed client with one or more local token images."""
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import auto_trust
import fixed_pair_link as link
import fixed_pair_scope
import fixed_views as views
from verify import unique
from verify_pair_bundle import compare


@dataclass
class Project:
    paths: list
    indices: list
    rules: object
    requests: list | None
    peer_requests: list | None
    profiles: dict

    @property
    def roles(self):
        return dict(zip(self.rules.tokens, (f"provider{i}" for i in self.indices), strict=True))


def profiles(spec):
    """Only compiler hints belong here. The caller chooses the proof policy."""
    if not isinstance(spec, dict) or spec.keys() - {"client", "providers"}:
        raise ValueError("optimization accepts client and providers profiles")
    result = {}
    for key, hints in spec.items():
        fields = {"expectedCalls", "callWeights", "mixedJumps"}
        if key == "providers":
            fields.update(("directEntry", "zeroTransferPercent", "compactDebits", "fuseWidths", "compactIndexed"))
        if not isinstance(hints, dict) or hints.keys() - fields:
            raise ValueError(f"unsupported {key} optimization")
        options = {}
        for flag, arg in (("mixedJumps", "mixed_jumps"), ("compactDebits", "compact_debits"),
                          ("compactIndexed", "compact_indexed"), ("fuseWidths", "fuse_widths"),
                          ("directEntry", "guarded")):
            if flag in hints:
                if type(hints[flag]) is not bool:
                    raise ValueError(f"{flag} must be boolean")
                options[arg] = not hints[flag] if flag == "directEntry" else hints[flag]
        if "expectedCalls" in hints:
            count = hints["expectedCalls"]
            if type(count) is not int or count < 0:
                raise ValueError("expectedCalls must be a natural number")
            options["expected_calls"] = count
        if "callWeights" in hints:
            from fem import method_weights
            weights = hints["callWeights"]
            if not isinstance(weights, dict) or not weights or any(type(n) is not int for n in weights.values()):
                raise ValueError("callWeights requires a nonempty object with natural number values")
            options["call_weights"] = method_weights([f"{name}={value}" for name, value in weights.items()])
        if "zeroTransferPercent" in hints:
            pct = hints["zeroTransferPercent"]
            if type(pct) is not int or not 0 <= pct <= 100 or not {"expectedCalls", "callWeights"} & hints.keys():
                raise ValueError("zeroTransferPercent requires 0..100 and expectedCalls or callWeights")
            options["zero_transfer_percent"] = pct
        result[key] = options
    return result


def read(source):
    spec = json.loads(source.read_text(), object_pairs_hook=unique)
    required = {"client", "providers", "rules"}
    if (not isinstance(spec, dict) or not required <= spec.keys() or
            spec.keys() - required - {"clientScope", "peerScope", "optimization"}):
        raise ValueError("project needs client, providers, rules and optionally clientScope, peerScope, optimization")

    def path(name):
        if not isinstance(name, str) or not name.strip():
            raise ValueError("expected a project file name")
        return (source.parent / name).absolute()

    def scope(key):
        return fixed_pair_scope.read(path(spec[key])) if key in spec else None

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
    return Project(paths, indices, rules, scope("clientScope"), scope("peerScope"),
                   profiles(spec.get("optimization", {})))


def compile_project(plan, programs, trust, out):
    views.build_modules(*views.MIXED, *link.dependencies(plan.rules),
                        *(m for p in programs for m in views.address_modules(p)),
                        *(m for p in programs for m in views.shared_modules(p)))

    def generate(i, path, program):
        options = plan.profiles.get("providers" if i else "client", {})
        files = views.generate_package("build", path, None, trust, program, mixed_built=True, **options)
        return program, path.stem, files

    with ThreadPoolExecutor(max_workers=views.workers()) as pool:
        items = list(pool.map(generate, range(len(plan.paths)), plan.paths, programs))
    # Replay the joint theorem once. It contains constructor and runtime
    # obligations for each distinct image, including the client.
    abi, expected, proof, binding, namespaces = link.assemble(
        items, plan.rules.tokens, plan.indices, trust, [], requests=plan.requests,
        peer_requests=plan.peer_requests, rules=plan.rules)
    with TemporaryDirectory() as folder:
        report = auto_trust.check({"Certificate.lean": "import Expected\n" + proof, "abi.json": abi},
                                  Path(folder), expected, "import Expected\nimport Certificate\n" + binding,
                                  trust, namespaces)
    auto_trust.publish(out / "Linked.lean", expected + proof + binding, report, announce=False)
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
            "distinct": plan.rules.distinct, "product": plan.rules.products,
            "liquidity": plan.rules.liquidity,
            "clientScopeRequests": len(plan.requests or []),
            "peerScopeRequests": len(plan.peer_requests or [])}
    if plan.profiles:
        info["compilerOptions"] = plan.profiles
    (out / "project.json").write_text(json.dumps(info, indent=2, sort_keys=True) + "\n")


def run(action, source, directory, trust):
    plan = read(source)
    for path in plan.paths:
        views.validate("explain", path, None, trust)
    programs = [path.read_text() for path in plan.paths]
    if plan.requests and not views.address_modules(programs[0]):
        raise ValueError("clientScope requires a pair-table client")
    if action == "explain":
        print("Client", plan.paths[0].name)
        for field, i in zip(plan.rules.tokens, plan.indices, strict=True):
            print(f"{field} -> provider{i} ({plan.paths[i].name})")
        print("Pair scope requests, client and providers", len(plan.requests or []), len(plan.peer_requests or []))
        if plan.profiles:
            print("Compiler options", json.dumps(plan.profiles, sort_keys=True))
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
    print("Requires deployed images, valid activation, covered and separated keys and local-only direct calls.")
    print("Receipts may revert. No gas guarantee. See Linked.lean for the exact premises.")

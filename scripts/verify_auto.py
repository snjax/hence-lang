"""Verify the literal source, ABI and both code images without invoking the optimizer."""
import argparse
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import auto_parameter
import auto_trust
import auto_instruction
import auto_pack
import lake_build
from auto_ast import Image, body_offset, formula
from auto_proof import LEAF_IMPORT, POSITIVE_DEBIT, generate
from verify_fixed import ROOT, run, unique
from verify_inventory import WORK, literal, obj

FILES = ("source.hence", "abi.json", "plan.json", "runtime.hex", "creation.hex", "AutoProof.lean")

SUPPORT = ("Hence.DSL.Property.Unique", "Hence.IR.Auto.FullMathCode", "Hence.DSL.Conservation", "Hence.IR.Auto.Extension", "Hence.IR.Auto.Footprint", "Hence.IR.Auto.Word", "Hence.IR.Auto.Power", "Hence.IR.Auto.Parameter", "Hence.IR.Auto.Batch",
           "Hence.IR.Auto.Grouped", "Hence.IR.Auto.Indexed",
           "Hence.IR.Auto.Events", "Hence.IR.Auto.Arguments", "Hence.IR.Auto.Leaf",
           "Hence.IR.Auto.Instruction", "Hence.IR.Auto.Lifecycle.Deploy",
           "Hence.IR.Auto.Lifecycle.Parameter", "Hence.IR.Auto.Lifecycle.Batch")


def require_source(raw):
    if not 0 < len(raw) <= 16384:
        raise ValueError("expected 1..16384 source bytes")
    WORK.mkdir(exist_ok=True)


def dependencies(*modules):
    if lake_build.using_prebuilt_imports():
        lake_build.build(*modules)
    else:
        run(ROOT, "build", *modules)


def parse(raw, *, direct=False):
    return parse_many(raw, direct=direct)[0]


def parse_many(first, *rest, direct=False):
    """One Lean invocation per request. Only immutable JSON is shared across equal inputs."""
    sources = (first, *rest)
    for raw in sources:
        require_source(raw)
    sources = tuple(map(bytes, sources))
    # Linked claims can combine proofs beyond the individual package.
    # For a direct replay the regenerated input determines all dependencies.
    dependencies(*(() if direct else SUPPORT), "Hence.IR.Auto.Export")
    with TemporaryDirectory(dir=WORK) as tmp:
        unique = dict.fromkeys(sources)
        paths = []
        for i, raw in enumerate(unique):
            path = Path(tmp) / ("source.hence" if i == 0 else f"source{i}.hence")
            path.write_bytes(raw)
            paths.append(str(path))
        rows = run(ROOT, "env", "lean", "--run", "scripts/Auto.lean", *paths)
        encoded = dict(zip(unique, rows.removesuffix("\n").split("\n"), strict=True))
        return [json.loads(encoded[raw]) for raw in sources]


def require_supported(parsed, *, direct=False):
    if parsed["ast"]["contract"].get("relations"):
        if direct:
            from auto_relation import describe
            describe(parsed)
            return parsed
        raise ValueError("binary relation bytecode requires a standalone indexed package. "
                         "Use prove --indexed-relation for a storage proof")
    return parsed


def checked_image(package, parsed, *, direct=False):
    require_supported(parsed, direct=direct)
    raw = (package / "plan.json").read_bytes()
    plan = json.loads(raw, object_pairs_hook=unique)
    relation = parsed["ast"]["contract"].get("relations")
    required = {"slots", "mode", "entries", "derived"}
    if relation:
        required |= {"relation", "capacity"}
    if (not isinstance(plan, dict) or set(plan) - {"packing", "banks", "wide"} != required
            or raw != obj(plan)):
        raise ValueError("invalid plan")
    if (package / "abi.json").read_bytes() != obj(parsed["abi"]):
        raise ValueError("ABI differs from source")
    spec = parsed["ast"]["contract"]
    if relation:
        from auto_relation import MAX_CAPACITY
        if (relation != [plan["relation"]] or type(plan["capacity"]) is not int or
                plan["capacity"] != MAX_CAPACITY or plan["mode"] != "linear" or
                "packing" in plan or "wide" in plan or plan.get("banks", []) != spec["fields"]):
            raise ValueError("invalid indexed Auto layout or capacity")
    slots, entries, mode = plan["slots"], plan["entries"], plan["mode"]
    derived = plan["derived"]
    names = spec["scalars"] + spec["addresses"]
    if not isinstance(slots, dict) or not isinstance(derived, dict):
        raise ValueError("invalid layout")
    packing = auto_pack.read(plan)
    wide = auto_pack.read_wide(plan, packing)
    if not set(wide) <= set(spec["scalars"]):
        raise ValueError("invalid two-word scalar")
    if packing and ("constructor" in parsed or any(
            k not in spec["scalars"] for p in packing for k in (p.low, p.high))):
        raise ValueError("packing requires scalar fields with literal initialization")
    fields = set(slots) | {p.high for p in packing}
    if (fields.intersection(derived) or fields | set(derived) != set(names)
            or not set(spec["addresses"]) <= set(slots)
            or any(type(i) is not int or not 0 <= i < 256 for i in slots.values())
            or len(set(slots.values())) != len(slots)):
        raise ValueError("expected one distinct slot per scalar")
    if mode not in ("high", "low", "linear", "compact", "fused", "local", "grouped") and not (type(mode) is int and 1 <= mode <= 32):
        raise ValueError("invalid index function")
    rt = literal(package, "runtime.hex", 24576)
    if mode in ("compact", "fused", "local", "grouped") and len(rt) < 3:
        raise ValueError("truncated compact header")
    methods = spec["methods"]
    if (not isinstance(entries, list) or len(entries) != len(methods) or not entries
            or any(type(pc) is not int or not 0 <= pc < len(rt) for pc in entries)):
        raise ValueError("invalid entry points")
    terminal = entries.index(min(entries))
    starts = [pc + body_offset(mode, tag, m, last=j == terminal)
              for j, (pc, tag, m) in enumerate(zip(entries, parsed["selectors"], methods))]
    # The plan proposes physical locations. Replay checks the bytecode against
    # that layout and the original DSL, including the constructor writes.
    return Image(rt, {k: slots[k] for k in names if k in slots}, mode, entries,
                 starts, {k: formula(v, fields) for k, v in derived.items()}, packing,
                 auto_pack.bank_order(plan, spec.get("fields", ())), wide=wide)


def deployment(abi, batch):
    """Select the exact deployment predicate and constructor witnesses for a package."""
    if batch:
        dependency = "Batch"
        parser = "DSL.Source.Factory.parse"
        claim = "∃ d entry l bs, IR.Auto.Constructed raw d entry l bs"
        fields = "Generated.ctor, Generated.layout, Generated.bindings"
    elif any(x["type"] == "constructor" for x in json.loads(abi)):
        dependency = "Parameter"
        parser = "DSL.Source.Factory.parse"
        claim = "∃ d entry l k bits, IR.Auto.Parameterized raw d entry l k bits"
        fields = "Generated.ctor, Generated.layout, _, _"
    else:
        dependency = "Deploy"
        parser = "DSL.Source.parse"
        claim = "∃ d l xs, IR.Auto.Verified raw d l xs"
        fields = "Generated.layout, Generated.assignments"
    return dependency, parser, claim, fields


def uniqueness(factory, *, raw=None, runtime=None, name="Generated"):
    """Direct deployments also check SameReceipt. Links hide their deployment
    witness, so bind the source and the calldata guarantee to the same peer.
    """
    entry = "entry" if factory else "d.initializer"
    claim = f"DSL.Contract.Determined d {entry}"
    evidence = f"{name}.UniqueState.determined"
    if raw is None and runtime is None:
        return claim, evidence
    if raw is None or runtime is None:
        raise ValueError("linked source and runtime must be supplied together")
    claim += f" ∧ IR.Auto.Extension.Transparent d {list(runtime)}"
    evidence += f", {name}.transparent"
    # The link hides its contract witness. Both predicates require the exact
    # parser result on these bytes, including any constructor arguments.
    if factory:
        source = f"∃ d entry, DSL.Source.Factory.Translation {raw} ⟨⟨d,[]⟩,entry⟩"
        ctor = f"{name}.ctor, "
    else:
        source = f"∃ d, DSL.Source.Translation {raw} ⟨d,[]⟩"
        ctor = ""
    return f"({source} ∧ {claim})", f"⟨{name}.spec, {ctor}{name}.verified.source, {evidence}⟩"


def checked_fees(abi, fees):
    """Only ABI names from the independently parsed interface may reach Lean."""
    from auto_spec import quote, seq
    names = [row["name"] for row in json.loads(abi) if row["type"] == "function"]
    if (not fees or len(names) != len(fees) or len(set(names)) != len(names)
            or any(type(k) is not int or not 0 <= k < 2**64 for k in fees)):
        raise ValueError("invalid Auto frame limits")
    return seq(f"({quote(name)}, {k})" for name, k in zip(names, fees))


def replay_targets(expected, certificate):
    """Read the two locally generated import prefixes, never the supplied package."""
    allowed = {*SUPPORT, "Hence.IR.Auto.Relation.Mixed", "Hence.IR.Auto.Relation.Join",
               "Hence.IR.Auto.Relation.Funding",
               "Hence.IR.Auto.Relation.Lifecycle", "Hence.IR.Auto.Relation.Lifecycle.Factory",
               "Hence.IR.Auto.Relation.Runtime", "Hence.IR.Auto.Relation.Blocks",
               "Hence.IR.Auto.Relation.World", "Hence.IR.Auto.Deploy", "Hence.IR.Auto.Payload", "Hence.IR.Auto.Compact",
               "Hence.IR.Auto.FrameGas", "Hence.IR.Auto.Fulfillment", "Hence.IR.Auto.CreationGas",
               "Hence.IR.Auto.ConstructorGas",
               "Hence.DSL.Source.Json", "Hence.DSL.Determinism", "Hence.Automation.Solver"}
    targets = set()
    for text in (expected, certificate):
        if not text.startswith("import "):
            raise ValueError("missing generated Auto imports")
        for line in text.splitlines():
            if not line.startswith("import "):
                break
            module = line.removeprefix("import ")
            if module not in allowed:
                raise ValueError("unsupported generated Auto import")
            targets.add(module)
    return sorted(targets)


def gas_request(init, abi, fees, creation_limit, *, factory, indexed=False):
    """Pin the deployment bytes, ABI arity and budgets before reading any proof."""
    price_import = table = ""
    deploy_claim = deploy_evidence = ""
    if (fees is None) != (creation_limit is None):
        raise ValueError("expected both creation and frame limits")
    if fees is not None:
        if type(creation_limit) is not int or not 0 <= creation_limit < 2**64:
            raise ValueError("invalid Auto creation limit")
        outcome = "Relation.Funding" if indexed else "Fulfillment"
        price_import = f"import Hence.IR.Auto.{outcome}\n"
        if not factory:
            price_import += "import Hence.IR.Auto.CreationGas\n"
            deploy_claim = f"IR.Auto.CreationGas {list(init)} code {creation_limit} ∧\n    "
        else:
            price_import += "import Hence.IR.Auto.ConstructorGas\n"
            ctor, = [r for r in json.loads(abi) if r["type"] == "constructor"]
            arity = len(ctor["inputs"])
            deploy_claim = f"IR.Auto.ConstructorGas {list(init)} code {arity} {creation_limit} ∧\n    "
        deploy_evidence = "Generated.creationBound, "
        table = checked_fees(abi, fees)
    return price_import, deploy_claim, deploy_evidence, table


def certify(raw, init, runtime, abi, proof, *, batch=False, trust=None, fees=None, creation_limit=None):
    # The request is elaborated first. The proof producer never supplies
    # any part of this statement or the ABI emitted by the Lean parser.
    dependency, parser, claim, fields = deployment(abi, batch)
    unique, determined = uniqueness(dependency != "Deploy")
    lifecycle = "Plain d" if dependency == "Deploy" else "Factory d entry"
    rule = {"Deploy": "plain", "Parameter": "single", "Batch": "batch"}[dependency]
    price_claim = price_evidence = ""
    result_claim = result_evidence = ""
    price_import, deploy_claim, deploy_evidence, table = gas_request(
        init, abi, fees, creation_limit, factory=dependency != "Deploy")
    if fees is not None:
        price_claim = f"IR.Auto.GasSpec d j f {table} ∧\n      "
        price_evidence = "Generated.metered.gas h, "
        result_claim = f"IR.Auto.Fulfilled d l j f o {table} ∧\n        "
        result_evidence = (f"IR.Auto.fulfill {determined} (Generated.metered.gas h) exec "
                           "(cert.explains h exec),\n      ")
    expected = f"""import Hence.IR.Auto.Lifecycle.{dependency}
import Hence.DSL.Source.Json
import Hence.DSL.Determinism
import Hence.IR.Auto.Footprint
import Hence.IR.Auto.Extension
{price_import}namespace Hence.Request
set_option maxRecDepth 32000
def raw : List Nat := {list(raw)}
def code : EVM.Bytes := {list(runtime)}
def Delivery : Prop :=
  {claim} {list(init)} code ∧
    IR.Auto.StorageMap d l ∧
    IR.Auto.Lifecycle.{lifecycle} l {list(init)} code ∧
    {unique} ∧
    {deploy_claim}∀ j f, IR.Auto.WorldReady d l code j f →
      {price_claim}IR.Auto.WorldSpec d l j f ∧ IR.Auto.Extension.SameReceipt d j f ∧
      ∃ o, World.Execution.run j f = some o ∧ IR.Auto.WorldPost d l code j f o ∧
        {result_claim}IR.Auto.Explains d l j f o ∧ IR.Auto.Footprint d l j f o
def exportABI : IO Unit := match {parser} raw with
  | .error _ => throw (IO.userError "invalid DSL")
  | .ok p => IO.println ("ABI " ++ p.abiJson.compress)
#eval exportABI
end Hence.Request
"""
    binding = f"""import Expected
import Certificate
namespace Hence.Request
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem delivered : Delivery :=
  ⟨Generated.spec, {fields}, Generated.verified, Generated.storageMap,
    IR.Auto.Lifecycle.{rule} Generated.verified Generated.storageMap Generated.transparent,
    {determined}, {deploy_evidence}by
    intro j f h
    have cert := Generated.verified.runtime
    obtain ⟨o, exec, post⟩ := cert.receipt h
    exact ⟨{price_evidence}cert.world h, Generated.transparent.receipt cert h, o, exec, post, {result_evidence}cert.explains h exec,
      cert.footprint Generated.storageMap h exec post⟩⟩
#print axioms delivered
end Hence.Request
"""
    return replay(proof, expected, binding, trust, abi,
                  "auto-" + dependency + ("-gas" if fees is not None else ""))


def replay(proof, expected, binding, trust, abi, inventory):
    certificate = proof.decode()
    dependencies(*replay_targets(expected, certificate))
    with TemporaryDirectory(dir=WORK) as tmp:
        return auto_trust.check({"Certificate.lean": certificate, "abi.json": abi},
                                Path(tmp), expected, binding, trust, ("Generated",),
                                inventory=inventory)


def _evidence(package, raw, parsed, *, create=False, trust=None, gas=False, direct=False, price_targets=None):
    """Check the envelope and reconstruct a proof. Callers must replay it."""
    extra = {"trust.json"} if trust else set()
    if not create and (package.is_symlink() or {f.name for f in package.iterdir()}
                       != {*FILES, *extra, "manifest.json"} or
                       any(f.is_symlink() or not f.is_file() for f in package.iterdir())):
        raise ValueError("unexpected package contents")
    if (package / "source.hence").read_bytes() != raw:
        raise ValueError("source mismatch")
    image = checked_image(package, parsed, direct=direct)
    init = literal(package, "creation.hex", 49152)
    # The marker selects a reconstruction only. Compare the entire file
    # with that reconstruction before allowing any Lean process to use it.
    main = package / "AutoProof.lean"
    supplied = None if create else main.read_bytes()
    stored = gas if create else supplied.startswith(b"import Hence.IR.Auto.FrameGas\n")
    indexed = bool(parsed["ast"]["contract"].get("relations"))
    prices = _prices(parsed, image, init, price_targets) if stored else None
    try:
        if indexed:
            import auto_relation_proof
            # The first mixed-constructor release omitted a blank line before
            # each plain debit update. Select between the two complete local
            # reconstructions, never normalize or elaborate the supplied text.
            compact = False
            if supplied is not None and "constructor" not in parsed:
                compact = any(access.debit and f"\n\ntheorem changes{j} ".encode() not in supplied
                              for j, access in enumerate(auto_relation_proof.describe(parsed)))
            parts = auto_relation_proof.generate(raw, parsed, image, init, trust=trust,
                                                 compact_debits=compact, **(prices or {}))
        else:
            leaves = create or (LEAF_IMPORT + "\n").encode() in supplied
            instructions = create or (auto_instruction.IMPORT + "\n").encode() in supplied
            positive_debits = create or (POSITIVE_DEBIT + "\n").encode() in supplied
            parts = generate(raw, parsed, image, init, trust=trust, leaves=leaves,
                             instructions=instructions, positive_debits=positive_debits, **(prices or {}))
        proof = ("\n".join(parts) + "\n").encode()
    except (IndexError, KeyError, UnboundLocalError) as ex:
        raise ValueError("unsupported code path in candidate") from ex
    if create:
        main.write_bytes(proof)
    elif supplied != proof:
        raise ValueError("proof differs from required statement")
    manifest = obj({f: hashlib.sha256((package / f).read_bytes()).hexdigest() for f in FILES})
    if not create and not trust and (package / "manifest.json").read_bytes() != manifest:
        raise ValueError("stale manifest")
    return (init, image.runtime, proof, manifest), prices


def evidence(package, raw, parsed, *, create=False, trust=None):
    """Linked claims consume the same reconstructed source as direct replay."""
    return _evidence(package, raw, parsed, create=create, trust=trust)[0]


def _prices(parsed, image, init, targets=None):
    from auto_gas import limits
    from auto_constructor_gas import limit
    module = "ConstructorGas" if "constructor" in parsed else "CreationGas"
    imports = ("Hence.IR.Auto.Fulfillment", "Hence.IR.Auto." + module)
    # An upgrade can build these imports with its joint theorem. The
    # constructor and frame limits still depend on each package's own image.
    if targets is None:
        dependencies(*imports)
    else:
        targets.update(imports)
    creation = limit(parsed, image, init)
    methods = parsed["ast"]["contract"]["methods"]
    if parsed["ast"]["contract"].get("relations"):
        import auto_relation
        mixed = "constructor" in parsed
        accesses = auto_relation.project(parsed)[0] if mixed else auto_relation.describe(parsed)
        fees = limits(image, methods, indexed=accesses, mixed=mixed)
    else:
        fees = limits(image, methods)
    abi = obj(parsed["abi"])
    if [r["name"] for r in json.loads(abi) if r["type"] == "function"] != [m["name"] for m in methods]:
        raise ValueError("ABI order differs from method declarations")
    checked_fees(abi, fees)
    return dict(fees=fees, creation_limit=creation)


def _report(raw, parsed, init, runtime, used, *, fees, creation_limit):
    methods = parsed["ast"]["contract"]["methods"]
    arity = len(parsed["constructor"]["inputs"]) if "constructor" in parsed else 0
    scope = "entered Auto frame, WorldReady, before refunds, excluding static violations"
    if parsed["ast"]["contract"].get("relations"):
        scope += ", sound indexed layout, registry exhaustion may revert"
    return dict(methods={m["name"]: k for m, k in zip(methods, fees)}, unmatched=500,
                creation=dict(gas=creation_limit, inputs=arity, initSha256=hashlib.sha256(init).hexdigest(),
                              scope="Cancun creation, zero value, 160-bit sender, exact ABI width, add accessFee"),
                runtimeSha256=hashlib.sha256(runtime).hexdigest(),
                sourceSha256=hashlib.sha256(raw).hexdigest(),
                scope=scope,
                trust=used if used is not None else "kernel")


def audit(package, raw, parsed, *, create=False, trust=None, gas=False, cover=None):
    indexed = bool(parsed["ast"]["contract"].get("relations"))
    if indexed and trust not in (None, "native"):
        raise ValueError("indexed Auto supports standalone strict or native verification only")
    if trust in ("z3", "cvc5"):
        dependencies("Hence.Automation.Solver")
    (init, runtime, proof, manifest), prices = _evidence(
        package, raw, parsed, create=create, trust=trust, gas=gas, direct=True)
    name = parsed["ast"]["contract"]["name"]
    suffix = f" + {32*len(parsed['constructor']['inputs'])} argument" if "constructor" in parsed else ""
    print(f"Checking {name}, {len(init)}{suffix} creation and {len(runtime)} runtime bytes", flush=True)

    def deliver(certificate, prices):
        if indexed:
            from auto_relation import request
            batch = auto_parameter.batch(parsed)
            expected, binding = request(raw, init, runtime, batch=batch, abi=obj(parsed["abi"]), **(prices or {}))
            profile = "auto-relation-batch" if batch else "auto-relation"
            if prices:
                profile += "-gas"
            return replay(certificate, expected, binding, trust, obj(parsed["abi"]), profile)
        return certify(raw, init, runtime, obj(parsed["abi"]), certificate,
                       batch=auto_parameter.batch(parsed), trust=trust, **(prices or {}))

    report = deliver(proof, prices)
    if trust:
        encoded = obj(report)
        manifest = obj({**json.loads(manifest), "trust.json": hashlib.sha256(encoded).hexdigest()})
        if create:
            (package / "trust.json").write_bytes(encoded)
        elif ((package / "trust.json").read_bytes() != encoded or
              (package / "manifest.json").read_bytes() != manifest):
            raise ValueError("trust report or manifest differs from fresh replay")
        from collections import Counter
        counts = Counter(row["provider"] for row in report["additional"])
        print(f"Trusted facts  {dict(counts)}  see trust.json", flush=True)
    used, paths, stored = report, None, prices is not None
    if gas and not stored:
        # Qualifying a plain package keeps the original replay and trust receipt.
        image = checked_image(package, parsed, direct=True)
        prices = _prices(parsed, image, init)
        if indexed:
            from auto_relation_proof import generate as produce
        else:
            produce = generate
        parts = produce(raw, parsed, image, init, trust=trust, **prices)
        used = deliver(("\n".join(parts) + "\n").encode(), prices)
    limits = _report(raw, parsed, init, runtime, used, **prices) if prices else None
    if gas:
        print("Frame gas  " + json.dumps(limits, sort_keys=True), flush=True)
    if cover is not None:
        import auto_cover
        paths = auto_cover.verify(raw, init, runtime, parsed, cover, trust)
    if gas or cover is not None:
        from auto_conformance import summarize
        if indexed:
            profile = "relation-batch" if auto_parameter.batch(parsed) else "relation"
        else:
            profile, *_ = deployment(obj(parsed["abi"]), auto_parameter.batch(parsed))
        result = summarize(raw, init, runtime, manifest, profile, trust, report, limits, paths, stored=stored)
        print("Conformance  " + json.dumps(result, sort_keys=True), flush=True)
    if create:
        (package / "manifest.json").write_bytes(manifest)
    print(f"Verified {name} manifest {hashlib.sha256(manifest).hexdigest()}", flush=True)

    return init, runtime, proof, manifest


def indexed_evidence(package, raw, parsed, trust):
    """Only callers with a relation-specific delivery theorem can use this evidence."""
    if trust and (package / "trust.json").exists():
        return audit(package, raw, parsed, trust=trust)
    return _evidence(package, raw, parsed, direct=True)[0]


def linked_evidence(package, raw, parsed, trust, *, price_targets=None):
    # A strict package can also feed a trusted proof. Before combining proofs,
    # independently re-establish each input package's own trust receipt.
    require_supported(parsed)
    if trust and (package / "trust.json").exists():
        return audit(package, raw, parsed, trust=trust)
    return _evidence(package, raw, parsed, price_targets=price_targets)[0]


def verify(source: Path, bundle: Path, *, trust=None, gas=False, cover=None):
    raw = Path(source).read_bytes()
    audit(Path(bundle), raw, parse(raw, direct=True), trust=trust, gas=gas, cover=cover)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("bundle", type=Path)
    args = parser.parse_args()
    verify(args.source, args.bundle)

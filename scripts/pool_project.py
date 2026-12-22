"""Plan, prove or independently verify a pool deployment from one closed .hence file."""
import argparse
from contextlib import contextmanager, nullcontext
from dataclasses import dataclass, replace
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
from tempfile import TemporaryDirectory

import pool_workspace as ws
import link_proof as lp
import link_stable as stable
from stable_proof import Pricing
from stable_views import Getter
from verify_link import compare, files


@dataclass(frozen=True)
class Request:
    profile: str
    origin: lp.Origin | None
    pins: tuple
    gas: int
    size: int


def has_contract(source):
    return source.partition(b"}")[2].lstrip(b" \r\n\t").startswith(b"contract")


def parse_all(sources):
    """Use one trusted Lean invocation, passing only snapshots of source bytes."""
    lp.WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=lp.WORK) as tmp:
        paths = []
        for i, source in enumerate(sources):
            if len(source) > 1024:
                raise ValueError("project exceeds 1024 bytes")
            path = Path(tmp) / f"input{i}.hence"
            path.write_bytes(source)
            paths.append(str(path))
        lines = lp.run(lp.ROOT, "env", "lean", "--run", "scripts/PoolPlan.lean", *paths).splitlines()
    if len(lines) != len(paths):
        raise ValueError("unexpected parser output")
    return lines


def decode(line):
    if line.startswith("error "):
        raise ValueError(line[6:])
    name, *raw = line.split()
    if name not in ("Liquidity", "V1", "Stable"):
        raise ValueError("unexpected parser profile")
    sender, nonce, gas, size, *pins = map(int, raw)
    return Request(name, lp.Origin(sender, nonce) if sender else None, tuple(pins), gas, size)


@dataclass(frozen=True)
class Plan:
    source: bytes
    request: Request
    link: lp.Link | stable.Binding
    declaration: str
    net_permille: int | None = None
    inferred_rate: bool = False

    @property
    def full(self):
        return has_contract(self.source)

    @property
    def profile(self):
        return self.request.profile

    @property
    def stable(self):
        return self.profile == "Stable"

    @property
    def addresses(self):
        return (self.link.pool, self.link.a, self.link.b) + ((self.link.c,) if self.stable else ())

    @property
    def names(self):
        return stable.IMAGES if self.stable else self.link.images

    @property
    def module(self):
        return "StableLink" if self.stable else lp.PACKAGE

    def price(self, images):
        price = stable.prices if self.stable else lp.gas
        init, runtime = (images[name] for name in self.names[:2])
        _, base, total = price(init, runtime)
        size = len(runtime)
        if self.request.gas and total > self.request.gas:
            raise ValueError(f"pool deployment needs {total} gas, maxPoolGas = {self.request.gas}")
        if self.request.size and size > self.request.size:
            raise ValueError(f"pool runtime needs {size} bytes, maxPoolBytes = {self.request.size}")
        return base, total, size

    @property
    def pricing(self):
        if self.stable and self.full:
            info = self.link.pricing.parameters
            if self.link.getters:
                info["getters"] = [vars(row) for row in self.link.getters]
            return info
        if self.net_permille is None:
            return {}
        return dict(netPermille=self.net_permille, feePermille=1000-self.net_permille)

    def preview(self, images):
        _, total, size = self.price(images)
        order = stable.ORDER if self.stable else ("assetA", "assetB", "pool")
        origin = self.request.origin
        return dict(profile=self.profile, **self.pricing, project_sha256=hashlib.sha256(self.source).hexdigest(),
                    addresses={k: f"0x{a:040x}" for k, a in zip(("pool", *order[:-1]), self.addresses)},
                    create=(dict(sender=f"0x{origin.sender:040x}", nonce=origin.nonce, order=order)
                            if origin else None),
                    pool_deploy_gas_empty_access_list=total, pool_runtime_bytes=size,
                    sha256={k: hashlib.sha256(v).hexdigest() for k, v in images.items()})


def check_contracts(plan, sources):
    """Preflight the full contract with the same parser as the kernel."""
    lp.run(lp.ROOT, "build", "Hence.DSL.PoolSource", "Hence.IR.Parameters", "Hence.EVM.Keccak",
           "Hence.DSL.Contracts.V1", "Hence.DSL.Contracts.Liquidity",
           "Hence.DSL.Contracts.Stable")
    with TemporaryDirectory(dir=lp.WORK) as tmp:
        paths = []
        for i, source in enumerate(sources):
            path = Path(tmp) / f"input{i}.hence"
            path.write_bytes(source)
            paths.append(str(path))
        out = lp.run(lp.ROOT, "env", "lean", "--run", "scripts/PoolSource.lean", plan.profile,
                     *map(str, plan.addresses), *paths).splitlines()
    if len(out) != len(paths):
        raise ValueError("unexpected contract parser output")
    return out


def stable_options(result):
    """Read typed scalar getters and pricing operands from Lean preflight."""
    head, *rows = result.split(" view ")
    _, _, fee, admin, rate = head.split()
    getters = []
    for row in rows:
        index, name, field, output, selector = row.split()
        getters.append(Getter(int(index), name, field, output, int(selector)))
    return dict(pricing=Pricing(int(fee), int(admin), int(rate)), getters=tuple(getters))


def resolve(source):
    if len(source) > 6144:
        raise ValueError("pool project exceeds 6144 bytes")
    deployment = source.partition(b"}")[0] + b"}" if has_contract(source) else source
    request = decode(parse_all([deployment])[0])
    pins, origin, profile = request.pins, request.origin, request.profile
    if profile == "Stable":
        link = stable.locate(origin) if origin else stable.Binding(*pins)
        declaration = link.source + "\n"
    else:
        if origin:
            declaration = origin.link(profile)
        else:
            pool, a, b = pins
            declaration = (f"link {profile} nonzero outsideCancunPrecompiles {{\n  pool   := 0x{pool:040x},\n"
                           f"  assetA := 0x{a:040x},\n  assetB := 0x{b:040x}\n}}\n")
        link = lp.Link.parse(declaration)
    plan = Plan(source, request, link, declaration)
    if pins and pins != plan.addresses:
        raise ValueError("linked addresses disagree with the requested CREATE sequence")
    if plan.full:
        [result] = check_contracts(plan, [source])
        if match := re.fullmatch(r"ok (inferred )?([0-9]{3})", result):
            plan = replace(plan, net_permille=int(match[2]), inferred_rate=bool(match[1]))
        elif plan.stable and result.startswith("ok stable "):
            link = replace(link, **stable_options(result))
            plan = replace(plan, link=link, declaration=link.source + "\n")
        elif result != "ok":
            raise ValueError(result.removeprefix("error "))
    return plan


def compile_images(plan, *, weights=None):
    if plan.stable:
        return stable.assemble(plan.link, weights=weights)
    if weights:
        raise ValueError("pool --call-weight requires Stable")
    from link import compile_images as assemble
    return assemble(plan.link, net_permille=plan.net_permille)


def theorem(plan, images):
    base, total, size = plan.price(images)
    origin = plan.request.origin
    created = ""
    if origin:
        pool, a, b, *tail = plan.addresses
        n = origin.nonce
        if plan.stable:
            [c] = tail
            created = (f" ∧\n    EVM.Create.Sequence sender {n} {a} {b} {c} ∧\n"
                       f"    EVM.Create.Sequence sender ({n}+1) {b} {c} {pool} ∧\n"
                       f"    ({a} : World.Address) ≠ {pool}")
        else:
            created = f" ∧\n    EVM.Create.Sequence sender {n} {a} {b} {pool}"
    source_claim = (f"DSL.PoolSource.Translation projectSource {lp.literal(plan.addresses)} "
                    f"DSL.Examples.{plan.profile} ∧\n    ")
    parsed = " ⟨by decide +kernel⟩,"
    if plan.stable:
        p = plan.link.pricing
        source_claim += f"""(∀ g u : Nat, 0 < u →
      let f := DSL.Examples.StableMath.fee g
      DSL.Examples.StableMath.Floor g {p.fee} f ∧
      DSL.Examples.StableMath.Floor (g - f) u (DSL.Examples.StableMath.payout g u) ∧
      DSL.Examples.StableMath.Floor f {p.admin} (f / {p.admin}) ∧
      DSL.Examples.StableMath.Floor (f / {p.admin}) u (DSL.Examples.StableMath.admin g u)) ∧
    """
        parsed += "\n    fun g _ h => DSL.Examples.StableMath.rounded g h,"
    if plan.net_permille is not None:
        n = plan.net_permille
        # Both claims bind the entire specialized AST. The named form also
        # checks that the parser recovered the explicit coefficient.
        if not plan.inferred_rate:
            source_claim = (f"DSL.PoolSource.PricedTranslation projectSource {lp.literal(plan.addresses)} "
                            f"DSL.Examples.{plan.profile} {n} ∧\n    ")
        source_claim += f"""(∀ x y dx dy : Nat, 0 < x → (dy ≤ DSL.Examples.V1.exactIn x y dx ↔
      (1000 * x + {n} * dx) * dy ≤ {n} * dx * y)) ∧
    (∀ x y dx dy : Nat, dy < y → (DSL.Examples.V1.exactOut x y dy ≤ dx ↔
      1000 * (x * dy) < {n} * (dx * (y - dy)))) ∧
    """
        parsed += ("\n    fun _ _ _ _ h => DSL.Examples.V1.input_optimal h,"
                   "\n    fun _ _ _ _ h => DSL.Examples.V1.output_optimal h,")
        if plan.profile == "Liquidity":
            # Pin both numerators in the successful-history attribution.
            # An unchanged 3/1000 fee must fail even when the quote changed.
            source_claim += f"""(∀ (x y dx dy supply : Nat) (reverse : Bool),
      let row := DSL.Examples.Liquidity.Mark.fill x y dx dy supply reverse
      row.fees = {1000 - n} * (dx * (y - dy)) * supply^2 ∧
      row.rounding = ({n} * (dx * (y - dy)) - 1000 * (x * dy)) * supply^2) ∧
    """
            parsed += "\n    fun _ _ _ _ _ _ => ⟨rfl, rfl⟩,"
    params = dict(DEPTH=96000 if plan.full else 32000,
                  BUDGET=48000000 if plan.full else 12000000,
                  PLAN="(DSL.PoolSource.deployment projectSource)" if plan.full else "projectSource",
                  SOURCECLAIM=source_claim if plan.full else "",
                  PARSED=parsed if plan.full else "",
                  PROFILE=plan.profile, FAMILY=plan.profile.lower(), SOURCE=lp.literal(plan.source),
                  ADDRESSES=lp.literal(plan.addresses), SENDER="sender.val" if origin else 0,
                  NONCE=origin.nonce if origin else 0, TOTAL=total, BASE=base, SIZE=size,
                  CREATED=created, EVIDENCE=", createdAt" if origin else "")
    parser, _ = (lp.ROOT / "scripts/PoolPlan.lean").read_text().split("-- CLI\n")
    template = (lp.ROOT / "scripts/PoolRequest.lean.in").read_text()
    return "\n" + parser + re.sub(r"@([A-Z_]+)@", lambda m: str(params[m[1]]), template)


# A package must be independent of the checkout path and installation depth.
# Never resolve a dependency from the supplied project, even for local replays.
PORTABLE = b'path = "hence"\n'


def _local_path(folder):
    return ("path = " + json.dumps(os.path.relpath(lp.ROOT, folder)) + "\n").encode()


def _replace_path(folder, old, new):
    path = folder / "lakefile.toml"
    config = path.read_bytes()
    if not config.endswith(b'[[require]]\nname = "hence"\n' + old):
        raise ValueError("unexpected local Lake configuration")
    path.write_bytes(config[:-len(old)] + new)


@contextmanager
def local_engine(folder):
    """Bind a freshly generated project to the verifier for the duration of replay."""
    local = _local_path(folder)
    _replace_path(folder, PORTABLE, local)
    try:
        yield
    finally:
        _replace_path(folder, local, PORTABLE)


def write(folder, plan, images, *, supplied=None):
    extra = theorem(plan, images)
    origin = plan.request.origin
    if plan.stable:
        modules = stable.write(folder, plan.link, images, origin, supplied=supplied)
    else:
        _, modules = lp.proof(folder, plan.declaration, images, origin, net_permille=plan.net_permille)
    (folder / "project.hence").write_bytes(plan.source)
    root = folder / (plan.module + ".lean")
    imports = "import Hence.DSL.PoolSource\n" if plan.full else ""
    root.write_text(imports + root.read_text() + extra)
    _replace_path(folder, _local_path(folder), PORTABLE)
    return modules


def audit(folder, plan, images, modules, *, portable_config):
    roots = [f"Hence.{plan.profile}.requested"]
    origin = plan.request.origin
    if plan.stable:
        stable.audit(folder, plan.link, images, origin, modules, extra_roots=roots)
    else:
        lp.audit(folder, plan.declaration, images, plan.link, modules, origin, extra_roots=roots)
    path = folder / "manifest.json"
    info = json.loads(path.read_bytes())
    if plan.full and origin is not None:
        import pool_closure
        pool_closure.check(folder, info["axioms"], plan.profile)
    info["sha256"]["project.hence"] = hashlib.sha256(plan.source).hexdigest()
    if portable_config is not None:
        info["sha256"]["lakefile.toml"] = hashlib.sha256(portable_config).hexdigest()
    info["project"] = dict(profile=plan.profile, **plan.pricing, maxPoolGas=plan.request.gas or None,
                           maxPoolBytes=plan.request.size or None, runtimeBytes=plan.price(images)[2])
    path.write_text(json.dumps(info, indent=2, sort_keys=True) + "\n")


def prove(plan, target, *, check, after_replay=None, weights=None):
    """Check only freshly reconstructed local proof sources, even for --check."""
    if check and weights:
        raise ValueError("pool --call-weight is a build hint only")
    if plan.stable:
        ws.separate_package(target)
    if check and not target.is_dir():
        raise ValueError("missing input package")
    if target.exists() and not (target / "project.hence").is_file():
        raise ValueError("expected an existing pool package or a new output directory")
    supplied = files(target) if target.exists() else None
    if supplied is not None:
        if supplied.get(Path("project.hence")) != plan.source:
            raise ValueError("package does not match the exact project source")
        if supplied.get(Path("link.hence")) != plan.declaration.encode("utf-8"):
            raise ValueError("package does not match the resolved addresses")
    images = ({key: lp.read_image(target / (key + ".hex")) for key in plan.names}
              if check else compile_images(plan, weights=weights))
    target.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=target.parent) as tmp:
        folder = Path(tmp)
        modules = write(folder, plan, images, supplied=supplied)
        config = Path("lakefile.toml")
        canonical = (folder / config).read_bytes()
        legacy = False
        if supplied is not None:
            # Legacy packages are accepted only at their original relative
            # location. Match every byte before translating the old marker.
            legacy_config = canonical[:-len(PORTABLE)] + _local_path(folder)
            if legacy_config != canonical and supplied.get(config) == legacy_config:
                legacy = True
                supplied[config] = canonical
            if plan.stable:
                compare({k: v for k, v in supplied.items() if k not in stable.GENERATED}, files(folder))
            else:
                compare(supplied, files(folder), initial=True)
        with ws.stable_build(folder, target, modules) if plan.stable else nullcontext():
            with local_engine(folder):
                audit(folder, plan, images, modules, portable_config=None if legacy else canonical)
                if after_replay is not None:
                    after_replay(folder)
            if supplied is not None:
                compare(supplied, files(folder))
            else:
                shutil.copytree(folder, target, ignore=shutil.ignore_patterns(".lake", "lake-manifest.json"))
    print(f"Verified {plan.profile} project at {target}")


def execute(args, source, weights=None):
    allowed = {"command", "engine", "source", "package"}
    if weights:
        if args.command != "build":
            raise ValueError("pool --call-weight is a build hint only")
        allowed.add("call_weight")
    for key, value in vars(args).items():
        if key not in allowed and value is not None and value is not False and value != []:
            raise ValueError(f"pool does not accept --{key.replace('_', '-')}")
    plan = resolve(source.read_bytes())
    if args.command == "explain":
        print(json.dumps(plan.preview(compile_images(plan)), indent=2, sort_keys=True))
        return
    if weights:
        return prove(plan, args.package.absolute(), check=False, weights=weights)
    prove(plan, args.package.absolute(), check=args.command == "verify")


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("source", type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--plan", action="store_true", help="preview addresses, bytes and gas without a proof")
    mode.add_argument("--out", type=Path, help="build and verify a new package")
    mode.add_argument("--check", type=Path, help="reconstruct proofs from a supplied package and verify them")
    args = parser.parse_args()
    try:
        with args.source.open("rb") as f:
            plan = resolve(f.read(6145))
        if args.plan:
            print(json.dumps(plan.preview(compile_images(plan)), indent=2, sort_keys=True))
        else:
            prove(plan, args.check or args.out, check=args.check is not None)
    except (ValueError, OSError) as e:
        raise SystemExit(str(e)) from e


if __name__ == "__main__":
    main()

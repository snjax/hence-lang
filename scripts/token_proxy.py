"""Produce a single-issuance ERC20 proxy and two separately certified implementations."""
import argparse
import json
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

from account_proxy import Config, text_address
import verify_token_proxy as checker
import fixed_supply as fixed

ROOT = fixed.ROOT
SITES = checker.SITES


def fees(init, code, execution):
    return (53000 + 2 * ((len(init) + 31) // 32) + sum(4 if b == 0 else 16 for b in init)
            + execution + 200 * len(code))


def images(params, config):
    versions = [fixed.compile_images(p) for p in params]
    shells = [(bytes.fromhex("34600e576102c58060125f395ff35b5f5ffd") + code, code)
              for _, code in versions]
    code = config.runtime(wide=True)
    prefix = bytearray(versions[0][0][:97])
    fixed.replace_push(prefix, 70, 2, 709, len(code))
    return [*shells, (bytes(prefix) + code, code)]


def prepare(folder, sources, config):
    params = [fixed.parse(s) for s in sources]
    if len(params) != 2 or len({(p.supply, p.decimals) for p in params}) != 1:
        raise ValueError("Both versions must have identical issuance and decimals")
    bundle = images(params, config)
    plan = {k: (v if k == "nonce" else text_address(v)) for k, v in vars(config).items()}
    folder.mkdir(parents=True, exist_ok=True)
    for site, (init, code), cost in zip(SITES, bundle, (170, 170, 24006)):
        plan[site + "Gas"] = fees(init, code, cost)
        for kind, data in (("creation", init), ("runtime", code)):
            (folder / f"{site}.{kind}.hex").write_text("0x" + data.hex() + "\n")
    (folder / "plan.json").write_text(json.dumps(plan, indent=2) + "\n")
    for site, source in zip(SITES, sources):
        (folder / (site + ".fem")).write_bytes(source.encode("ascii"))
    return plan


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    checker.arguments(parser)
    parser.add_argument("-o", "--output", type=Path, required=True)
    parser.add_argument("--check", action="store_true", help="rebuild and compare the whole package")
    args = parser.parse_args()
    sources = [args.first.read_bytes(), args.second.read_bytes()]
    target = args.output.absolute()
    if args.check and not target.is_dir():
        raise SystemExit("Missing package")
    target.parent.mkdir(parents=True, exist_ok=True)
    admin = args.admin or args.sender
    fixed.run(ROOT, "build", "FormalEVM.Token.ProxyScope")
    config = Config.derive(args.sender, args.nonce, admin)
    with TemporaryDirectory(dir=target.parent) as tmp:
        folder = Path(tmp)
        plan = prepare(folder, [s.decode("ascii") for s in sources], config)
        checker.verify(folder, folder, sources, args.sender, args.nonce, admin, create=True)
        if target.exists():
            if fixed.files(target) != fixed.files(folder):
                raise SystemExit("Proxy package differs. Use another output directory.")
        else:
            shutil.copytree(folder, target, ignore=shutil.ignore_patterns(".lake", "lake-manifest.json"))
    print(f"Verified ERC20 proxy {plan['proxy']} in {target}")


if __name__ == "__main__":
    main()

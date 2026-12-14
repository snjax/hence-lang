"""Link and prove a Liquidity or V1 pool and its two fixed-supply ERC20 instances."""
import argparse
import shutil
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from link_proof import ROOT, Link, arguments, audit, proof, read_image, request
from verify_link import compare, files, verify


def compile_images(link, *, net_permille=None):
    if str(ROOT / "backend") not in sys.path:
        sys.path.insert(0, str(ROOT / "backend"))
    if link.v1:
        from v1 import artifacts as assemble
    else:
        from liquidity import artifacts as assemble
    if net_permille is not None and not link.v1:
        raise ValueError("a custom netPermille requires V1")
    kwargs = {} if net_permille is None else {"net_permille": net_permille}
    artifacts = assemble(link.pool, link.a, link.b, **kwargs)
    return {
        key: bytes.fromhex(artifacts[key + ".hex"].removeprefix("0x")) if key.startswith(link.prefix + ".")
        else read_image(ROOT / "backend" / (key + ".hex"))
        for key in link.images
    }


def generate(source, target, origin=None):
    images = compile_images(Link.parse(source))
    target.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=target.parent) as tmp:
        folder = Path(tmp)
        link, modules = proof(folder, source, images, origin)
        if target.exists():
            compare(files(target), files(folder), initial=True)
        audit(folder, source, images, link, modules, origin)
        if target.exists():
            compare(files(target), files(folder))
        else:
            shutil.copytree(folder, target, ignore=shutil.ignore_patterns(".lake", "lake-manifest.json"))
    print(f"Verified PoolLink at {target}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="independently verify an existing package")
    args = arguments(parser)
    try:
        source, origin = request(args)
        (verify if args.check else generate)(source, args.output, origin)
    except (ValueError, OSError) as e:
        raise SystemExit(str(e)) from e


if __name__ == "__main__":
    main()

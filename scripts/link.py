"""Link and prove a Liquidity pool and its two fixed-supply ERC20 instances."""
import argparse
import shutil
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from link_proof import IMAGES, ROOT, Link, arguments, audit, proof, read_image, request
from verify_link import compare, files, verify


def compile_images(link):
    sys.path.insert(0, str(ROOT / "backend"))
    import liquidity
    artifacts = liquidity.artifacts(link.pool, link.a, link.b)
    return {
        key: bytes.fromhex(artifacts[key + ".hex"].removeprefix("0x")) if key.startswith("liquidity.")
        else read_image(ROOT / "backend" / (key + ".hex"))
        for key in IMAGES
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

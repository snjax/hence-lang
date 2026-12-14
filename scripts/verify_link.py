"""Check a delivered LP package against a chosen link, without using the assembler.

Only read supplied files as data. Rebuild trusted local proof templates from
the candidate images in a fresh project. Only that project is executed.
"""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from link_proof import IMAGES, Link, arguments, audit, proof, read_image, request


def files(folder):
    result = {}
    for f in folder.rglob("*"):
        rel = f.relative_to(folder)
        if rel.parts[0] == ".lake" or str(rel) == "lake-manifest.json":
            continue
        if f.is_symlink():
            raise ValueError(f"unexpected link {rel}")
        if f.is_file():
            result[rel] = f.read_bytes()
    return result


def compare(delivered, expected, *, initial=False):
    pending = {Path(name + ".json") for name in ("liquidity.abi", "token.abi", "manifest")} if initial else set()
    changed = [str(k) for k in (delivered.keys() | expected.keys()) - pending
               if delivered.get(k) != expected.get(k)]
    if changed:
        raise ValueError("package mismatch " + ", ".join(sorted(changed)))


def verify(source, target, origin=None):
    Link.parse(source)
    if not target.is_dir():
        raise ValueError(f"missing package {target}")
    delivered = files(target)
    images = {name: read_image(target / (name + ".hex")) for name in IMAGES}
    target.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=target.parent) as tmp:
        folder = Path(tmp)
        link, modules = proof(folder, source, images, origin)
        compare(delivered, files(folder), initial=True)
        audit(folder, source, images, link, modules, origin)
        compare(delivered, files(folder))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    args = arguments(parser)
    try:
        source, origin = request(args)
        verify(source, args.output, origin)
    except (ValueError, OSError) as e:
        raise SystemExit(str(e)) from e


if __name__ == "__main__":
    main()

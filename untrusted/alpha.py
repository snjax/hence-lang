"""Create and check the split alpha source distribution from a committed tree."""
import argparse
import gzip
import hashlib
import io
import json
from pathlib import Path
import subprocess
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parents[1]
VERSION = json.loads((ROOT / "package.json").read_bytes())["version"]
NAME = "hence-" + VERSION


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def source():
    rev = git("rev-parse", "HEAD").decode().strip()
    stamp = int(git("show", "-s", "--format=%ct", rev))
    tree = {}
    with tarfile.open(fileobj=io.BytesIO(git("archive", "--format=tar", rev))) as archive:
        for entry in archive:
            if entry.isdir():
                continue
            if not entry.isfile():
                raise ValueError(entry.name)
            tree[entry.name] = (archive.extractfile(entry).read(), bool(entry.mode & 0o111))
    if json.loads(tree["package.json"][0])["version"] != VERSION:
        raise ValueError("commit the CLI version before packing a release")
    policy = json.loads(tree["trusted/modules.json"][0])
    roles = {}
    for role, paths in policy.items():
        for path in paths:
            if role in ("execution", "specification", "statements"):
                path = "Hence/" + path + ".lean"
            if path not in tree or path in roles:
                raise ValueError("missing or repeated module " + path)
            roles[path] = "trusted/" + role
    for name in tree["trusted/roots.txt"][0].decode().splitlines():
        path = "Hence/" + name + ".lean"
        if path not in tree:
            raise ValueError("missing dependency " + path)
        roles.setdefault(path, "trusted/definitions")
    for path in tree:
        if path.startswith(("trusted/", "untrusted/", "docs/")) or path.endswith(".md"):
            continue
        roles.setdefault(path, "untrusted")
    return rev, stamp, tree, roles


def fixtures(folder):
    paths = [folder / "CountProof.lean"]
    for name in ("Claim", "Count"):
        base = folder / name
        if base.is_symlink() or not base.is_dir():
            raise ValueError(base)
        paths.extend(base.iterdir())
        for required in ("abi.json", "creation.hex", "runtime.hex"):
            if not (base / required).is_file():
                raise ValueError(base / required)
    result = {}
    for p in sorted(paths):
        if not p.is_file() or p.is_symlink() or p.suffix not in (".lean", ".hex", ".json", ".hence"):
            raise ValueError(p)
        result["artifacts/" + p.relative_to(folder).as_posix()] = (p.read_bytes(), False)
    return result


def manifest(rev, files, roles):
    entries = {path: dict(sha256=digest(data), executable=exe, role=roles.get(path))
               for path, (data, exe) in files.items()}
    info = dict(version=VERSION, revision=rev, files=entries)
    return (json.dumps(info, indent=2, sort_keys=True) + "\n").encode()


def pack(folder, output):
    rev, stamp, files, roles = source()
    files.update(fixtures(folder))
    files["alpha.json"] = manifest(rev, files, roles), False
    output.mkdir(parents=True, exist_ok=True)
    target = output / (NAME + ".tar.gz")
    with tempfile.TemporaryDirectory(dir=output) as tmp:
        tmpfile = Path(tmp) / target.name
        with tmpfile.open("wb") as raw, gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0) as gz, \
                tarfile.open(fileobj=gz, mode="w|", format=tarfile.GNU_FORMAT) as tar:
            for path, (data, exe) in sorted(files.items()):
                # Store one physical copy. The build paths are backwards hard links.
                primary = roles[path] + "/" + path if path in roles else path
                entry = tarfile.TarInfo(NAME + "/" + primary)
                entry.mtime = stamp
                entry.mode = 0o755 if exe else 0o644
                entry.size = len(data)
                tar.addfile(entry, io.BytesIO(data))
                if primary != path:
                    link = tarfile.TarInfo(NAME + "/" + path)
                    link.type, link.linkname = tarfile.LNKTYPE, entry.name
                    link.mtime, link.mode = stamp, entry.mode
                    tar.addfile(link)
        tmpfile.replace(target)
    checksum = digest(target.read_bytes()) + "  " + target.name + "\n"
    (output / (target.name + ".sha256")).write_text(checksum)
    print(checksum, end="")


def check(folder, against_git):
    index = folder / "alpha.json"
    content = index.read_bytes()
    info = json.loads(content)
    entries = info["files"]
    if info["version"] != VERSION:
        raise ValueError("wrong version")
    if against_git:
        rev, _, files, roles = source()
        files.update(fixtures(folder / "artifacts"))
        if manifest(rev, files, roles) != content:
            raise ValueError("index differs from HEAD or package contents")
    expected = {"alpha.json"}
    for path, item in entries.items():
        locations = [path]
        if item["role"]:
            locations.append(item["role"] + "/" + path)
        for name in locations:
            p = folder / name
            if p.is_symlink() or not p.is_file() or digest(p.read_bytes()) != item["sha256"]:
                raise ValueError("modified or missing " + name)
            if bool(p.stat().st_mode & 0o111) != item["executable"]:
                raise ValueError("wrong executable bit " + name)
            expected.add(name)
    for top in folder.iterdir():
        if top.name in (".lake", ".work") and top.is_dir() and not top.is_symlink():
            continue
        for p in [top, *top.rglob("*")]:
            if p.is_symlink() or (not p.is_dir() and p.relative_to(folder).as_posix() not in expected):
                raise ValueError("unexpected path " + str(p))
    print("Checked", len(entries), "files and both source trees at", info["revision"])


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    commands = cli.add_subparsers(dest="command", required=True)
    build = commands.add_parser("pack")
    build.add_argument("fixtures", type=Path)
    build.add_argument("--output", type=Path, default=ROOT / "dist")
    check_cli = commands.add_parser("check")
    check_cli.add_argument("folder", type=Path, nargs="?", default=ROOT)
    check_cli.add_argument("--against-git", action="store_true")
    args = cli.parse_args()
    if args.command == "pack":
        pack(args.fixtures, args.output)
    else:
        check(args.folder.resolve(), args.against_git)

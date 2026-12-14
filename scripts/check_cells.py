"""Specialize general history and exit theorems to each local release example."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import cell
import test_cell
import verify

PROOFS = {"Sample": ["pinned", "strictExit", "lifetime", "spectrum"],
          "Smoother": ["pinned", "strictExit", "lifetime", "extremal"],
          **{name: ["pinned", "strictExit", "lifetime", "boundaryExit"]
             for name in ("Sum", "Mixed", "CheckedSum")},
          **{name: ["pinned", "strictExit", "lifetime", "reachable"]
             for name in ("SampleAccount", "MixedAccount", "SumAccount", "CheckedAccount")}}


def specialize(path, package, folder):
    name = path.stem
    raw = path.with_suffix(".lean.in").read_text()
    for tag, image in (("INIT", "creation"), ("RUNTIME", "runtime")):
        raw = raw.replace(f"@{tag}@", str(list(bytes.fromhex(package[image + ".hex"]))))
    prefix = "FormalEVM.Certificates." + name + "."
    roots = [prefix + item for item in PROOFS[name]]
    text = raw + "".join(f"#print axioms {root}\n" for root in roots)
    src = folder / "Consequences.lean"
    src.write_text(text)
    env = verify.environment(folder)
    proc = subprocess.run(["lean", "--trust=0", f"--root={folder}", "-o",
                           src.with_suffix(".olean"), src], env=env, cwd=verify.ROOT,
                          text=True, capture_output=True)
    if proc.returncode:
        raise SystemExit(proc.stdout + proc.stderr)
    seen = re.findall(r"^'(\S+)' depends on axioms: \[([^\]]*)\]$", proc.stdout, re.M)
    if ([root for root, _ in seen] != roots or
            any(set(axioms.split(", ")) - verify.ALLOWED for _, axioms in seen)):
        raise SystemExit("Unexpected roots or axioms in " + name + "\n" + proc.stdout)
    replay = subprocess.run(["leanchecker", "-v", "Consequences"], env=env, cwd=verify.ROOT,
                            text=True, capture_output=True)
    if replay.returncode or re.findall(r"^replaying (\S+)$", replay.stdout, re.M) != ["Consequences"]:
        raise SystemExit("Replay failed\n" + replay.stdout + replay.stderr)
    print(proc.stdout.strip())
    package["Consequences.lean"] = text


def build(path):
    with TemporaryDirectory(dir=verify.WORK) as tmp:
        folder = Path(tmp)
        source = path.read_bytes().decode("utf-8")
        package = cell.checked(source, folder)
        test_cell.reject(source, package, folder)
        specialize(path, package, folder)
        out = verify.WORK / path.stem
        out.mkdir(exist_ok=True)
        for item, contents in package.items():
            (out / item).write_text(contents)


def suite():
    verify.WORK.mkdir(exist_ok=True)
    examples = sorted(path for category in ("cells", "smoothing", "deferred", "accounts")
                      for path in (verify.ROOT / "examples" / category).glob("*.fem"))
    if {path.stem for path in examples} != PROOFS.keys():
        raise SystemExit("Missing or unexpected stateful formula examples")
    with ThreadPoolExecutor(max_workers=2) as jobs:
        list(jobs.map(build, examples))


if __name__ == "__main__":
    suite()

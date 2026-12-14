"""Certify that two concrete per-owner packages preserve each other's states and successful calls."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import verify
import verify_cell


@dataclass(frozen=True)
class Input:
    source: str
    package: dict

    @staticmethod
    def read(path, folder=None):
        source = path.read_bytes().decode("utf-8")
        return Input(source, verify.read(folder or verify.WORK / verify_cell.contract(source)))


def revision(number, item):
    ns, proofs = f"Revision{number}", f"Proofs{number}"
    name = verify_cell.contract(item.source)
    init, runtime, inline = [bytes.fromhex(item.package[tag + ".hex"].strip().removeprefix("0x"))
                             for tag in ("creation", "runtime", "inline")]
    if not all((init, runtime, inline)):
        raise ValueError("Empty code")
    meter = json.loads(item.package["meter.json"], object_pairs_hook=verify.unique)
    spec, link = verify_cell.obligation(item.source, init, runtime, inline, meter,
                                        namespace=ns, proofs=proofs, models=f"Models{number}")
    root, flag, _ = verify_cell.profile(meter["layout"])
    if not root.startswith("Proof.Account"):
        raise ValueError("Account package required")
    spec += f"""
namespace FormalEVM.{ns}
def image : Proof.Account.Revision :=
  ⟨{name}, {list(init)}, {list(runtime)}, {root}.prices{flag},
   {meter["creationIntrinsic"]}, {meter["deployment"]}, {meter["inlineGas"]}⟩
end FormalEVM.{ns}
"""
    # Namespacing is only for the witness. The independent specification above
    # is elaborated before either witness module is imported.
    witness = item.package["Certificate.lean"]
    witness = witness.replace("FormalEVM.Certificates.", f"FormalEVM.{proofs}.")
    witness = witness.replace("FormalEVM.Examples", f"FormalEVM.Models{number}")
    witness = witness.replace(f"Examples.{name}", f"Models{number}.{name}")
    if not link.startswith("import Expected\nimport Certificate\n"):
        raise ValueError("Unrecognized delivery module")
    return spec, witness, link.split("\n", 2)[2], f"{proofs}.{name}"


def modules(first, second):
    left, right = revision(1, first), revision(2, second)
    result = {}
    for number, (spec, witness, _, _) in enumerate((left, right), 1):
        result[f"Spec{number}"] = "import FormalEVM.Proof.Account.Pair\n" + spec
        result[f"Witness{number}"] = witness
    result["Required"] = """import Spec1
import Spec2

namespace FormalEVM
def UpgradeClaim : Prop :=
  Revision1.Delivery ∧ Revision2.Delivery ∧
  Proof.Account.Revision.Compatible Revision1.image Revision2.image
end FormalEVM
"""
    a, b = left[3], right[3]
    result["Upgrade"] = f"""import Required
import Witness1
import Witness2

section
{left[2]}
end
section
{right[2]}
end

namespace FormalEVM
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

-- Compare independently parsed arithmetic trees once. This avoids reducing
-- two complete byte parsers during each use of definitional equality.
theorem upgradedShape : DSL.Account.Shape Revision2.image.model {a}.slot
    {a}.viewName {a}.updateName {a}.method.result {b}.guarded := by
  have agreement : {b}.method.result = {a}.method.result := by decide +kernel
  exact Eq.mp (congrArg (fun e => DSL.Account.Shape Revision2.image.model
    {a}.slot {a}.viewName {a}.updateName e {b}.guarded) agreement) {b}.shape

theorem upgradeChecked : UpgradeClaim := by
  refine ⟨Revision1.delivered, Revision2.delivered,
    {a}.slot, {a}.viewName, {a}.updateName, {a}.method.result,
    {a}.guarded, {b}.guarded, ?_⟩
  exact Proof.Account.pair Revision1.delivered.1 Revision2.delivered.1
    {a}.shape upgradedShape

#print axioms FormalEVM.upgradeChecked
end FormalEVM
"""
    return result


class Rejected(Exception):
    """The Lean compiler rejected one of the generated modules."""

    def __init__(self, module, diagnostic):
        super().__init__(diagnostic)
        self.module = module


def prove(first, second, folder):
    files = modules(first, second)
    env = verify.environment(folder)

    def compile_one(name):
        src = folder / (name + ".lean")
        src.write_text(files[name])
        run = subprocess.run(["lean", "--trust=0", f"--root={folder}", "-o",
                              src.with_suffix(".olean"), src], env=env, cwd=verify.ROOT,
                             text=True, capture_output=True)
        if run.returncode:
            raise Rejected(name, run.stdout + run.stderr)
        if name in {"Spec1", "Spec2"}:
            emitted = re.findall(r"^ABI (.*)$", run.stdout, re.M)
            if len(emitted) != 1:
                raise SystemExit("Missing or ambiguous ABI")
            item = first if name == "Spec1" else second
            verify.compare_abi(item.package, json.loads(emitted[0], object_pairs_hook=verify.unique))
        return run.stdout

    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(compile_one, ("Spec1", "Spec2")))
        list(pool.map(compile_one, ("Required", "Witness1", "Witness2")))
    output = compile_one("Upgrade")
    seen = re.findall(r"^'(\S+)' depends on axioms: \[([^\]]*)\]$", output, re.M)
    roots = ["FormalEVM.Revision1.delivered", "FormalEVM.Revision2.delivered", "FormalEVM.upgradeChecked"]
    if [name for name, _ in seen] != roots or any(
            set(values.split(", ")) - verify.ALLOWED for _, values in seen):
        raise SystemExit("Unexpected axioms or theorem names\n" + output)
    replay = subprocess.run(["leanchecker", "-v", *files], cwd=verify.ROOT, env=env,
                            text=True, capture_output=True)
    if replay.returncode or sorted(re.findall(r"^replaying (\S+)$", replay.stdout, re.M)) != sorted(files):
        raise SystemExit("Replay failed\n" + replay.stdout + replay.stderr)
    print(output.strip())
    return {name + ".lean": text for name, text in files.items()}


def checked(first, second):
    verify.WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=verify.WORK) as tmp:
        return prove(first, second, Path(tmp))


def export(files, out):
    out.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=out.parent) as tmp:
        pending = Path(tmp) / "pair"
        pending.mkdir()
        for name, content in files.items():
            (pending / name).write_text(content)
        if out.exists():
            raise SystemExit(f"Output already exists: {out}")
        pending.rename(out)


def compare(files, folder):
    if folder.is_symlink() or not folder.is_dir() or set(files) != {p.name for p in folder.iterdir()}:
        raise SystemExit("Unexpected proof inventory")
    for name, content in files.items():
        path = folder / name
        if path.is_symlink() or not path.is_file() or path.read_bytes() != content.encode():
            raise SystemExit("Unexpected proof: " + name)


def suite():
    examples = verify.ROOT / "examples/accounts"
    total, guarded, mean = [Input.read(examples / (name + ".fem"))
                            for name in ("SumAccount", "CheckedAccount", "SampleAccount")]
    import account_proxy
    proxy = account_proxy.suite(total, guarded)
    files = {name + ".lean": proxy[name + ".lean"] for name in modules(total, guarded)}
    for label, data in (("SumUpgrade", files), ("SumProxy", proxy)):
        out = verify.WORK / label
        out.mkdir(exist_ok=True)
        for name, text in data.items():
            (out / name).write_text(text)
        compare(data, out)
        digests = {name: hashlib.sha256(text.encode()).hexdigest() for name, text in data.items()}
        print(f"Replayed {label}. SHA256 " + json.dumps(digests, sort_keys=True))
    try:
        checked(mean, guarded)
    except Rejected as exc:
        msg = str(exc)
        if (exc.module != "Upgrade" or "is false" not in msg or
                "Proofs1.SampleAccount.method.result" not in msg or
                "Proofs2.CheckedAccount.method.result" not in msg):
            raise
        print("Rejected different formulas with identical public ABI")
    else:
        raise SystemExit("Accepted incompatible account revisions")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("--first", type=Path, help="first package, default .work/<name>")
    parser.add_argument("--second", type=Path, help="second package, default .work/<name>")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--out", type=Path, help="new directory for the six proof modules")
    mode.add_argument("--check", type=Path, help="compare the six modules with a fresh proof")
    args = parser.parse_args()
    try:
        files = checked(Input.read(args.before, args.first), Input.read(args.after, args.second))
    except Rejected as error:
        raise SystemExit(f"Lean did not certify {error.module}\n{error}") from None
    if args.out:
        export(files, args.out)
    if args.check:
        compare(files, args.check)
    print("Both deliveries and their state migration replayed. "
          "Code rebinding at call boundaries. No on-chain authorization claim.")


if __name__ == "__main__":
    main()

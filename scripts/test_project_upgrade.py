"""Check project upgrade policy, optionally replay SharePool with an additional getter."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

import verify_project_upgrade as up

ROOT = up.views.fixed.ROOT
POOL = ROOT / "examples/fixed/Pool.json"


def replacement(directory):
    spec = {key: str(POOL.parent / value) for key, value in json.loads(POOL.read_bytes()).items()}
    client = Path(spec["client"])
    old = client.read_text()
    getter = "  view totalShares() : uint256 => s.supply\n"
    assert old.count(getter) == 1 and "totalSupply(" not in old
    later = directory / client.name
    later.write_text(old.replace(getter, getter + getter.replace("totalShares", "totalSupply")))
    path = directory / POOL.name
    path.write_text(json.dumps(spec | {"client": str(later)}))
    return path


class TestTransition(unittest.TestCase):
    def test_roles(self):
        old = up.read(POOL, (), "native")
        with TemporaryDirectory() as folder:
            path = replacement(Path(folder))
            new = up.read(path, (), "native")
            rows = up.compatible(old, new)
            self.assertEqual(rows, list(dict.fromkeys(old[0].requests)))
            new[0].requests.append((42, 0, bytes.fromhex("18160ddd")))
            self.assertEqual(up.compatible(old, new), rows + [(42, 0, bytes.fromhex("18160ddd"))])
            new[0].indices[1] = 2
            with self.assertRaisesRegex(ValueError, "provider assignment"):
                up.compatible(old, new)
            new[0].indices[1] = 1
            new[1][1] += "\n-- changed provider\n"
            with self.assertRaisesRegex(ValueError, "provider contracts"):
                up.compatible(old, new)
            rules = Path(folder) / "other.rules"
            rules.write_text((POOL.parent / "SharePool.rules").read_text().replace("997", "998"))
            path.write_text(json.dumps(json.loads(path.read_bytes()) | {"rules": str(rules)}))
            with self.assertRaisesRegex(ValueError, "flow rules"):
                up.compatible(old, up.read(path, (), "native"))

    def test_trusted_inputs(self):
        with TemporaryDirectory() as folder:
            root = Path(folder)
            project = root / "project"
            project.mkdir()
            path = replacement(root)
            alias = root / "alias"
            alias.symlink_to(project)
            path.write_text(json.dumps(json.loads(path.read_bytes()) | {"rules": "alias/rules"}))
            with self.assertRaisesRegex(ValueError, "outside the candidate"):
                up.read(path, (project,), "native")
            with self.assertRaisesRegex(ValueError, "outside both"):
                up.verify(POOL, project, POOL, project, out=alias / "checked.lean")

    def test_binding(self):
        with TemporaryDirectory() as folder:
            roots = [Path(folder) / name for name in up.upgrade.VERSIONS]
            groups = []
            for root in roots:
                items = []
                for key in ("client", "provider1"):
                    target = root / key
                    target.mkdir(parents=True)
                    files = dict.fromkeys(("creation.hex", "runtime.hex"), "1234\n")
                    items.append(("", "", files))
                    for name, value in files.items():
                        (target / name).write_text(value)
                groups.append(items)
            up.bind_images(roots, groups)
            for root, items in zip(roots, groups, strict=True):
                for i, key in enumerate(("client", "provider1")):
                    for name in ("runtime.hex", "creation.hex"):
                        (root / key / name).write_text("1235\n")
                        with self.assertRaisesRegex(ValueError, "does not match"):
                            up.bind_images(roots, groups)
                        (root / key / name).write_text(items[i][2][name])
            # Both generated and linked images changed in v2. A client-only
            # replacement must still reject this provider change.
            (roots[1] / "provider1/runtime.hex").write_text("1235\n")
            groups[1][1][2]["runtime.hex"] = "1235\n"
            with self.assertRaisesRegex(ValueError, "differs from independent"):
                up.bind_images(roots, groups)


def check_roles(proof):
    # Exercise the actual Lean equality without rerunning bytecode replay.
    head, rest = proof.split("namespace LaterPeers\n", 1)
    later = rest.split("end FormalEVM.Request", 1)[0]
    assert later.count('"coinX", s.coinX') == later.count('"coinY", s.coinY') == 1
    swapped = later.replace('"coinX", s.coinX', '"coinX", s.coinY').replace('"coinY", s.coinY', '"coinY", s.coinX')
    obligation = swapped.split("Delivery ∧ ", 1)[1].strip()
    mutated = (head + "namespace LaterPeers\n" + swapped +
               f"example : {obligation} := fun _ => rfl\nend FormalEVM.Request\n")
    with unittest.TestCase().assertRaisesRegex(RuntimeError, r"(?i)type mismatch"):
        up.views.fixed._lake("env", "lean", "--trust=0", "--stdin", source=mutated)


def linked(folder, packages):
    new = replacement(folder)
    if packages:
        first, second = [p.resolve() for p in packages]
    else:
        first, second = folder / "old", folder / "new"
        for path, package in [(POOL, first), (new, second)]:
            up.project.run("build", path, package, "native")
    proof = folder / "Upgrade.lean"
    subprocess.run([sys.executable, "-B", "scripts/verify_project_upgrade.py", POOL, first,
                    new, second, "--trust", "native", "--out", proof], check=True, cwd=ROOT)
    check_artifacts(folder, proof, first, second)
    check_roles(proof.read_text())
    print("SharePool 13 -> 14 methods checked. Swapped role addresses and altered deliveries were rejected.")


def check_artifacts(folder, proof, first, second):
    text = proof.read_text()
    audit = json.loads(proof.with_suffix(".lean.trust.json").read_bytes())
    assert audit["policy"] == "native" and audit["theorem"] == "FormalEVM.Request.delivered"
    assert audit["sourceProofSHA256"] == sha256(proof.read_bytes()).hexdigest()
    assert {a["provider"] for a in audit["additional"]} == {"native_decide"}
    for name in ("PairHistory.Migration", "PairHistory.Upgrade", "PairScope.Both", "Timed.KeepsBehavior",
                 "Timed.KeepsABI", "EarlierPeers.assigned a = LaterPeers.assigned (migrate a)",
                 "theorem delivered : ProjectDelivery"):
        assert name in text, name
    for package, count in ((first, 13), (second, 14)):
        abi = json.loads((package / "client/abi.json").read_bytes())
        names = [e["name"] for e in abi if e["type"] == "function"]
        assert len(names) == count and ("totalSupply" in names) == (count == 14)
        linked_text = (package / "Linked.lean").read_text()
        for key in ("client", "provider1"):
            for part in ("creation", "runtime"):
                raw = (package / key / (part + ".hex")).read_text()
                literal = str(list(bytes.fromhex(raw)))
                assert literal in text and literal in linked_text
    clone = folder / "mutated"
    shutil.copytree(second, clone)
    for path in ("client/runtime.hex", "provider1/creation.hex", "provider1/runtime.hex",
                 "Linked.lean", "Linked.lean.trust.json", "project.json"):
        target = clone / path
        target.write_bytes(target.read_bytes() + b"00")
        with unittest.TestCase().assertRaisesRegex(ValueError, "differs from independent"):
            up.compare(second, clone)
        shutil.copyfile(second / path, target)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true")
    parser.add_argument("--packages", nargs=2, type=Path, metavar=("OLD", "NEW"))
    args = parser.parse_args()
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestTransition)
    if not unittest.TextTestRunner().run(suite).wasSuccessful():
        raise SystemExit(1)
    if args.linked or args.packages:
        with TemporaryDirectory() as tmp:
            linked(Path(tmp), args.packages)

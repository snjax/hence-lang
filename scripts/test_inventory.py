"""Build the three optimized examples and try corrupt proposals at proof level."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

import inventory
from verify_inventory import FILES, ROOT, WORK, certificate, parse, run

EXAMPLES = {
    "InventorySingle": ("Inventory", "toLeft toRight leftBalance rightBalance", "right"),
    "InventoryPair": ("Inventory", "toLeft toRight leftBalance rightBalance", None),
    "InventoryWarehouse": ("Warehouse", "refund stock restock inbound onHand returned", None),
}


def mutations(folder, raw, parsed):
    _, order, kept = EXAMPLES["InventorySingle"]
    plan, init, rt = inventory.assemble(parsed, order.split(), "sized", kept)
    proof = certificate(raw, plan, init, rt).split("theorem decoded")[0]
    # Ask the kernel for negative results on concrete bytes. No manifest or file
    # comparison is involved in rejecting these changes.
    locations = {
        "value": 0, "entry": 4, "minimum": 10, "sizeJump": 14, "tag": 18,
        "branch": 24, "terminal": plan["offsets"]["rightBalance"] - 4,
        "rejection": plan["fail"] + 3, "store": rt.index(b"\x55\x00"),
        "delta": rt.index(b"\x5f\x55\x00") - 1, "view": plan["offsets"]["rightBalance"] + 1,
    }
    for label, offset in locations.items():
        proof += (f"example : table.check scheme (runtime.set {offset} {rt[offset]^1}) "
                  f'(Complement.body scheme "right") = false := by decide +kernel -- {label}\n')
    for offset in (0, 10, len(init) - 1):
        proof += (f'example : Complement.checked scheme "right" (creation.set {offset} '
                  f"{init[offset]^1}) runtime = false := by decide +kernel\n")
    proof += """example : ¬ Layout scheme (fun _ => 0) := by decide +kernel
example : (DSL.Inventory.parse (sourceBytes.set 0 0)).toOption ≠ some scheme := by decide +kernel
example : table.check scheme runtime (Complement.body scheme "left") = false := by decide +kernel
end InventoryBundle
"""
    path = folder / "Controls.lean"
    path.write_text(proof)
    out = run(ROOT, "env", "lean", "--trust=0", str(path))
    if "warning:" in out:
        raise ValueError(out)
    print(f"Rejected {len(locations)+6} altered inventory proposals", flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--output", type=Path)
    cli.add_argument("--controls-only", action="store_true")
    args = cli.parse_args()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        root = Path(tmp)
        source = ROOT / "examples" / "inventory"
        small = (source / "Inventory.hence").read_bytes()
        parsed = parse(small)
        mutations(root, small, parsed)
        if args.controls_only:
            return
        for name, (example, order, kept) in EXAMPLES.items():
            raw = (source / f"{example}.hence").read_bytes()
            target = root / name
            target.mkdir()
            inventory.prepare(target, raw, parsed if raw == small else parse(raw), order.split(), "sized", kept)
            if json.loads((target / "plan.json").read_bytes())["router"] != "sized":
                raise ValueError("Unexpected fallback")
            if args.output:
                dest = args.output / name
                digests = json.loads((target / "manifest.json").read_bytes())
                if sorted(digests) != sorted(FILES):
                    raise ValueError("Unexpected files")
                digests["manifest.json"] = hashlib.sha256((target / "manifest.json").read_bytes()).hexdigest()
                if dest.exists() or dest.is_symlink():
                    if (dest.is_symlink() or not dest.is_dir() or
                            {p.name for p in dest.iterdir()} != set(digests) or
                            any(p.is_symlink() or not p.is_file() or
                                hashlib.sha256(p.read_bytes()).hexdigest() != digests[p.name]
                                for p in dest.iterdir())):
                        raise ValueError(f"Another package exists at {dest}")
                else:
                    shutil.copytree(target, dest)
                print(f"Replayed {name}. SHA256 " + json.dumps(digests, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()

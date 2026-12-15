"""Load every Batch module together before building the full proof library."""
from pathlib import Path

import lake_build

ROOT = Path(__file__).resolve().parents[1]


def check():
    # Building the leaves individually cannot detect duplicate declarations
    # in unrelated branches. Let Lean join them, without parsing source text.
    batch = ROOT / "FormalEVM/IR/Auto/Batch"
    modules = [".".join(p.relative_to(ROOT).with_suffix("").parts)
               for p in sorted(batch.rglob("*.lean"))]
    if not modules:
        raise SystemExit(f"No Batch modules found under {batch}")
    print(f"Checking joint imports of {len(modules)} Batch modules", flush=True)
    lake_build.build(*modules)
    imports = "".join(f"import {name}\n" for name in modules)
    result = lake_build.run(ROOT, "env", "lean", "--trust=0", "--stdin",
                            input=imports, text=True)
    if result.returncode:
        raise SystemExit("Joint import of Batch modules failed")


if __name__ == "__main__":
    check()

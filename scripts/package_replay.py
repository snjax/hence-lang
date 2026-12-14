"""Re-elaborate a generated statement outside the delivered package and replay its kernel declarations."""
import json
import os
from pathlib import Path
import re
import shutil
from tempfile import TemporaryDirectory

from verify_fixed import ALLOWED, ROOT, run
from verify_inventory import WORK


def check_roots(report, theorem):
    """Require exactly the requested declarations and audit each axiom list."""
    roots = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", report, re.M)
    names = (theorem,) if isinstance(theorem, str) else tuple(theorem)
    if (not names or tuple(name for name, _ in roots) != names or
            any(set(axioms.split(", ")) - ALLOWED for _, axioms in roots) or
            "warning:" in report):
        raise ValueError("unexpected axiom report\n" + report)


def replay(required, module, theorem):
    # The candidate folder is never on the import path. Compile an independent
    # statement in a new project whose sole dependency is the reviewed engine.
    with TemporaryDirectory(dir=WORK) as tmp:
        path = Path(tmp)
        shutil.copyfile(ROOT / "lean-toolchain", path / "lean-toolchain")
        (path / "lakefile.toml").write_text(f"""name = "proof-package"
defaultTargets = ["{module}"]

[[lean_lib]]
name = "{module}"

[[require]]
name = "formal-evm"
path = {json.dumps(os.path.relpath(ROOT, path))}
""")
        main = path / f"{module}.lean"
        main.write_bytes(required)
        run(path, "build")
        report = run(path, "env", "lean", "--trust=0", str(main))
        check_roots(report, theorem)
        log = run(path, "env", "leanchecker", "-v", module)
        if re.findall(r"^replaying (\S+)$", log, re.M) != [module]:
            raise ValueError("incomplete kernel replay\n" + log)

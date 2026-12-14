"""Untrusted routing hints from an imported DSL.Fixed.Interface declaration."""
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
DRIVER = ROOT / "scripts/FixedCatalogue.lean"


def catalogue(rows):
    """Map bare backend labels to selectors, wire widths and event topics."""
    methods, events = {}, {}
    selectors = set()
    for name, tag, width, view in rows["methods"]:
        if name in methods:
            raise ValueError(f"ambiguous method label {name}")
        if tag in selectors:
            raise ValueError(f"duplicate selector {tag:#010x}")
        methods[name] = (tag, width, view)
        selectors.add(tag)
    for name, topic in rows["events"]:
        if name in events:
            raise ValueError(f"ambiguous event label {name}")
        events[name] = topic
    return methods, events


def _lake(*args, source=None):
    result = subprocess.run(["lake", *args], cwd=ROOT, input=source, text=True,
                            stdout=subprocess.PIPE)
    if result.returncode:
        raise RuntimeError(f"lake {' '.join(args)} failed:\n{result.stdout}")
    return result.stdout


def load(module, interface):
    """Build the DSL module and evaluate only the named interface in Lean."""
    for name in (module, interface):
        if not all(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", part) for part in name.split(".")):
            raise ValueError(f"expected a Lean declaration name, got {name!r}")
    _lake("build", module, "FormalEVM.DSL.Fixed.Core", "FormalEVM.EVM.Keccak")
    source = (f"import {module}\n" + DRIVER.read_text() +
              f"\n#eval FormalEVM.DSL.Fixed.Interface.catalogue {interface}\n")
    return catalogue(json.loads(_lake("env", "lean", "--stdin", source=source)))

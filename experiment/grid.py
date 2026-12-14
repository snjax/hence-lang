"""Reuse the two pre-states and the size grid of the 3pool bench in Lean."""
import json
from pathlib import Path
data = json.loads(Path("curve/observations.json").read_text())
source = ["-- From grid.py and curve/observations.json", "namespace Curve.Grid",
          "def pools : List (Nat × Nat × Nat) := ["]
for label in ("initial_add", "remove_one"):
    x,y,z = data[label]["state"]["reserves"]
    source.append(f"  ({x},{y*10**12},{z*10**12}),")
source[-1] = source[-1][:-1] + "]"
source.append("end Curve.Grid")
Path("generated/Reserves.lean").write_text("\n".join(source)+"\n")

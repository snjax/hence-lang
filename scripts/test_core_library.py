#!/usr/bin/env python3
"""Build every module under Hence/Core and check which axioms its theorems use.

`lake build` alone skips modules that Hence.lean does not import and accepts `sorry`.
"""
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = ("propext", "Classical.choice", "Quot.sound")
CHECK = """
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let own := env.header.moduleNames.zipIdx.filter fun (m, _) => (`Hence.Core).isPrefixOf m
  let mut names := #[]
  for (_, i) in own do names := names ++ env.header.moduleData[i]!.constNames
  let mut bad := 0
  let mut used : NameSet := {}
  for n in names do
    for a in ← liftCoreM (collectAxioms n) do
      used := used.insert a
      unless [ALLOWED].contains a do
        bad := bad + 1
        if bad ≤ 20 then logError m!"{n} depends on {a}"
  logInfo m!"Checked {names.size} declarations of {own.size} modules, axioms {used.toList}"
"""


def run(*command, **kwargs):
    print("+", *command[:3], "..." if len(command) > 3 else "", flush=True)
    subprocess.run(command, cwd=ROOT, check=True, **kwargs)


if __name__ == "__main__":
    modules = sorted(".".join(p.relative_to(ROOT).with_suffix("").parts) for p in (ROOT / "Hence").glob("Core/**/*.lean"))
    assert modules, "no Core modules"
    run("lake", "build", *modules)
    code = "".join(f"import {m}\n" for m in modules) + "import Lean\n"
    run("lake", "env", "lean", "--stdin", text=True,
        input=code + CHECK.replace("ALLOWED", ", ".join("`" + a for a in ALLOWED)))

#!/usr/bin/env python3
"""Build every module under Hence/Core, check which axioms its theorems use, and that no function runs as another one than it is.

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
  -- With its definition and other code behind it a file could prove everything by `native_decide`. Nobody knows a definition of
  -- an opaque function, so it contradicts nothing.
  for n in names do
    if (Compiler.getImplementedBy? env n).isSome && !(env.find? n matches some (.opaqueInfo _)) then
      bad := bad + 1
      logError m!"the compiled code of {n} is not that of its definition"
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

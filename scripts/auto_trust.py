"""Explicit trust policies for independently regenerated scalar certificates.

The verifier selects a policy. No package may enable its own assumptions.
Native facts and successful solver queries are collected from the actual
dependencies of Request.delivered, after elaboration of the final binding.
"""
import hashlib
import json
import re

from verify import ALLOWED

POLICIES = ("native", "z3", "cvc5")

REPORT = """
open Lean
run_cmd do
  for ax in ← Lean.collectAxioms `FormalEVM.Request.delivered do
    let ci ← Lean.getConstInfo ax
    let ty ← Lean.Elab.Command.liftTermElabM <| Lean.Meta.ppExpr ci.type
    IO.println ("FEM_AXIOM " ++ (Lean.Json.mkObj [("name", toJson ax.toString),
      ("claim", toJson ty.pretty)]).compress)
"""


def render(parts, policy):
    if policy is None:
        yield from parts
        return
    if policy not in POLICIES:
        raise ValueError("unknown verifier trust policy")
    solver = policy != "native"
    if solver:
        yield "import FormalEVM.Automation.Solver"
    for block in parts:
        # These are closed computations over the emitted code and source.
        # Expressions supplied by the user have already been reified.
        block = block.replace("decide +kernel", "native_decide")
        if solver:
            # Try the solver first on word bounds. Use it as a fallback
            # on residual equations. Do not send operational EVM frames.
            lines = []
            for line in block.splitlines(keepends=True):
                if line.startswith("  have exact") and " := " in line:
                    line = line.replace("(by omega)", f"(by first | fem_{policy} | omega)")
                elif line.strip() in ("| omega", "all_goals omega"):
                    line = line.replace("omega", f"(first | omega | fem_{policy})")
                elif "refine Storage.State.Valid.store" in line:
                    line = line.replace(" | omega |", f" | omega | fem_{policy} |")
                lines.append(line)
            block = "".join(lines)
        yield block


def _rows(text, marker):
    rows = {}
    for line in text.splitlines():
        if marker not in line:
            continue
        row = json.loads(line.split(marker, 1)[1])
        key = row.pop("name")
        if key in rows and rows[key] != row:
            raise ValueError("conflicting trust evidence")
        rows[key] = row
    return rows


class Audit:
    def __init__(self, policy):
        if policy not in POLICIES:
            raise ValueError("invalid trust policy")
        self.policy = policy
        self.report = None

    def collect(self, used, certificate, binding):
        queries = _rows(certificate, "FEM_QUERY ")
        facts = _rows(binding, "FEM_AXIOM ")
        if set(facts) != used:
            raise ValueError(f"inconsistent Lean axiom reports: {sorted(set(facts) ^ used)}")
        entries = []
        for name in sorted(used - ALLOWED):
            entry = dict(name=name, claim=facts[name]["claim"])
            if re.fullmatch(r"FormalEVM\.Generated\.\w+\._native\.native_decide\.ax(?:_\d+)+", name):
                entry["provider"] = "native_decide"
            elif (self.policy != "native" and name in queries
                  and re.fullmatch(rf"FormalEVM\.Generated\.\w+\._fem_{self.policy}(?:_\d+)+", name)
                  and queries[name]["solver"] == self.policy):
                query = queries[name]["query"]
                if not isinstance(query, str) or not query:
                    raise ValueError("missing solver input")
                entry.update(provider=self.policy, query=query, result="unsat",
                             sha256=hashlib.sha256(query.encode()).hexdigest())
            else:
                raise ValueError(f"unapproved assumption {name}")
            entries.append(entry)
        self.report = dict(policy=self.policy, theorem="FormalEVM.Request.delivered",
                           standard=sorted(used & ALLOWED), additional=entries)

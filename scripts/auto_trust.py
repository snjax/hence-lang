"""Explicit trust policies for independently regenerated scalar certificates.

The verifier selects a policy. No package may enable its own assumptions.
Native facts and successful solver queries are collected from the actual
dependencies of Request.delivered, after elaboration of the final binding.
"""
import hashlib
import json
import re

from verify import ALLOWED, replay

POLICIES = ("native", "z3", "cvc5")


class Tactics:
    """Choose proof tactics at each obligation, independently of source text."""
    def __init__(self, trust):
        if trust is not None and trust not in POLICIES:
            raise ValueError("unknown verifier trust policy")
        self.closed = "decide +kernel" if trust is None else "native_decide"
        self.solver = {"z3": "hence_z3", "cvc5": "hence_cvc5"}.get(trust)
        # Keep existing linear arithmetic and reserve SMT for residual goals.
        self.arithmetic = f"(first | omega | {self.solver})" if self.solver else "omega"


REPORT = """
open Lean
run_cmd do
  for ax in ← Lean.collectAxioms `Hence.Request.delivered do
    let ci ← Lean.getConstInfo ax
    let ty ← Lean.Elab.Command.liftTermElabM <| Lean.Meta.ppExpr ci.type
    IO.println ("HENCE_AXIOM " ++ (Lean.Json.mkObj [("name", toJson ax.toString),
      ("claim", toJson ty.pretty)]).compress)
"""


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


def solver_fact(name, policy):
    # Uniqueness obligations sit one namespace deeper than ordinary code proofs.
    owner = r"(?:\w+\.\w+|(?:Generated|Earlier|Later)\.UniqueState\.solved(?:Init|[0-9]+))"
    return re.fullmatch(rf"Hence\.{owner}\._hence_{policy}(?:_\d+)+", name)


class Audit:
    def __init__(self, policy, namespaces=("Generated",)):
        if policy not in POLICIES:
            raise ValueError("invalid trust policy")
        self.policy = policy
        self.namespaces = frozenset(namespaces)
        self.report = None

    def collect(self, used, certificate, binding):
        queries = _rows(certificate, "HENCE_QUERY ")
        facts = _rows(binding, "HENCE_AXIOM ")
        if set(facts) != used:
            raise ValueError(f"inconsistent Lean axiom reports: {sorted(set(facts) ^ used)}")
        entries = []
        for name in sorted(used - ALLOWED):
            parts = name.split(".")
            if len(parts) < 3 or parts[0] != "Hence" or parts[1] not in self.namespaces:
                raise ValueError(f"unapproved assumption {name}")
            entry = dict(name=name, claim=facts[name]["claim"])
            if re.fullmatch(r"Hence\.\w+\.\w+\._native\.native_decide\.ax(?:_\d+)+", name):
                entry["provider"] = "native_decide"
            elif (self.policy != "native" and name in queries
                  and solver_fact(name, self.policy)
                  and queries[name]["solver"] == self.policy):
                query = queries[name]["query"]
                if not isinstance(query, str) or not query:
                    raise ValueError("missing solver input")
                entry.update(provider=self.policy, query=query, result="unsat",
                             sha256=hashlib.sha256(query.encode()).hexdigest())
            else:
                raise ValueError(f"unapproved assumption {name}")
            entries.append(entry)
        self.report = dict(policy=self.policy, theorem="Hence.Request.delivered",
                           standard=sorted(used & ALLOWED), additional=entries)


def instrument(binding, trust, namespaces):
    audit = None
    if trust is not None:
        audit = Audit(trust, namespaces)
        binding = ("import Lean.Elab.Tactic.ElabTerm\nimport Lean.Util.CollectAxioms\n" +
                   binding.replace("#print axioms delivered", "") +
                   "#print axioms Hence.Request.delivered\n" + REPORT)
    return binding, audit


def check(package, folder, expected, binding, trust, namespaces, *, extensions=(),
          diagnostics=None, extension_diagnostics=None, inventory=None):
    binding, audit = instrument(binding, trust, namespaces)
    replay(package, folder, expected, binding, trust_audit=audit, extensions=extensions,
           diagnostics=diagnostics, extension_diagnostics=extension_diagnostics, inventory=inventory)
    return audit.report if audit else None


def check_output(out, trust):
    if out is None:
        return
    paths = [out]
    if trust:
        paths.append(out.with_name(out.name + ".trust.json"))
    for path in paths:
        if path.is_symlink() or path.exists():
            raise FileExistsError(path)


def regular(path):
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"expected a regular file at {path}")


class ProofOutput:
    """A new proof or a read-only replay of an independently regenerated one."""
    def __init__(self, out, trust, check, request):
        self.out, self.trust, self.check, self.request = out, trust, check, request
        if not check:
            check_output(out, trust)
            return
        if out is None:
            raise ValueError(f"--check requires --out with an existing {request} proof")
        regular(out)
        self.sidecar = out.with_name(out.name + ".trust.json")
        if trust:
            regular(self.sidecar)
        elif self.sidecar.exists() or self.sidecar.is_symlink():
            raise ValueError(f"unexpected trust report for strict {request}, specify the matching --trust explicitly")

    def _compare(self, path, expected, label):
        regular(path)
        with path.open("rb") as stream:
            if stream.read(len(expected) + 1) != expected:
                raise ValueError(f"{label} differs from the requested {self.request}: {path}")

    def compare(self, proof):
        # Supplied bytes are data only. The checker receives the local string.
        if self.check:
            self._compare(self.out, proof.encode(), "proof")

    def finish(self, proof, report):
        if not self.check:
            publish(self.out, proof, report)
            return
        if self.trust:
            self._compare(self.sidecar, encode_report(proof, report).encode(), "trust report")
        print(f"Verified existing {self.request} proof with {self.trust or 'strict'} replay.", self.out)


def bind_proof(proof, report):
    """Bind a trust report to the same certificate text with or without a sidecar."""
    report["sourceProofSHA256"] = hashlib.sha256(proof.encode()).hexdigest()


def encode_report(proof, report):
    bind_proof(proof, report)
    return json.dumps(report, sort_keys=True, indent=2) + "\n"


def publish(out, proof, report, *, announce=True):
    """The sidecar covers the entire delivered theorem, including linked programs."""
    if out is not None:
        out.parent.mkdir(parents=True, exist_ok=True)
        with out.open("x") as f:
            f.write(proof)
    if report is not None:
        from collections import Counter
        encoded = encode_report(proof, report)
        if out is None:
            print(encoded, end="")
        else:
            sidecar = out.with_name(out.name + ".trust.json")
            with sidecar.open("x") as f:
                f.write(encoded)
            if announce:
                counts = Counter(r["provider"] for r in report["additional"])
                print(f"Trusted facts  {dict(counts)}  see {sidecar}", flush=True)

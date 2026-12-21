"""Check the constructor and conservation against literal account book source."""
import json
import re
import subprocess
from tempfile import TemporaryDirectory
from pathlib import Path

import auto_trust
from check import check_axioms
import fixed_source
import lake_build

IMPORTS = ("Hence.DSL.Fixed.Property", "Hence.DSL.Fixed.BalanceRules")
PROJECTION = "Hence.IR.Auto.Batch.PairProjection"


def certificate(source):
    header = "".join(f"import {mod}\n" for mod in IMPORTS)
    claim = Path(__file__).with_name("BookSupply.lean.in").read_text()
    return header + fixed_source.declarations(source) + "\n" + claim


def preflight(source):
    """A rejected parse must stop before any dependent proofs are elaborated."""
    program = f"""import Hence.DSL.Fixed.Source
set_option maxRecDepth 64000
#eval show IO Unit from do
  match HenceSourceBook.parse {list(source)} with
  | .ok _ => pure ()
  | .error why => throw (IO.userError why)
"""
    result = lake_build.run(lake_build.ROOT, "env", "lean", "--trust=0", "--stdin",
                            input=program, capture_output=True, text=True)
    if result.returncode:
        raise ValueError((result.stdout + result.stderr).strip())


def linked(source, package, trust):
    """Keep the original package goal and prove the economic bound on its exact execution."""
    import fixed_views
    import fixed_pair_certificate
    import publication

    with TemporaryDirectory() as tmp:
        path = Path(tmp) / (fixed_source.NAMESPACE + ".lean")
        path.write_text(fixed_source.declarations(source))
        # The manifest is only a profile hint. Both routes regenerate every file
        # from the pinned raw bytes and check the original trust report first.
        info = json.loads((package / "assumptions.json").read_bytes())
        if not isinstance(info, dict) or info.get("profile") != "local":
            raise ValueError("expected a local account book package")
        local = "guardedEntry" in info
        verify = publication.run if local else fixed_views.run
        files = verify("verify", path, package, trust)

    direct = fixed_pair_certificate.direct(bytes.fromhex(files["runtime.hex"]))
    template = Path(__file__).with_name("BookLift.lean.in").read_text()
    lift = template.replace("@GUARDED@", "false" if direct else "true")
    model = Path(__file__).with_name("BookSupply.lean.in").read_text()
    imports = "".join(f"import {mod}\n" for mod in (*IMPORTS, PROJECTION))
    # Importing Remote.Replay in a single file reserves the tactic keyword
    # model. Escape the generated identifier in both the audit and the export.
    # Only generated Lean enters this string. The user source is a list of bytes.
    spec = re.sub(r"\bmodel\b", "«model»", files["Expected.lean"] + model)
    expected = imports + spec + lift
    goal = "Delivery ∧ LocalDelivery" if local else "Delivery"
    term = "original.1" if local else "original"
    policy = fixed_pair_certificate.local_policy(" false" if direct else "")
    binding = files["Request.lean"]
    if binding.count("theorem delivered :") != 1 or binding.count("#print axioms delivered") != 1:
        raise ValueError("missing package root")
    binding = binding.replace("theorem delivered :", "theorem original :").replace(
        "#print axioms delivered", f"""theorem stored : StoredSupply := by
  have cert := FixedRequest.certified
  rw [FixedRequest.safe_eq] at cert
  exact liftPhysical cert {policy} (by verify_no_peers _root_.HenceSourceBook.methods)

theorem delivered : ({goal}) ∧ SupplyDelivery ∧ StoredSupply :=
  ⟨original, liftIssue {term}, stored⟩
#print axioms delivered""")
    with TemporaryDirectory() as tmp:
        report = auto_trust.check(files, Path(tmp), expected, binding, trust, ("FixedRequest",),
                                  inventory="book-local-stored" if local else "book-stored")
    # Export the same statements, original proofs and proof of their consequence.
    header, body = fixed_views.certificate_parts(files["Certificate.lean"])
    return header + expected + body + binding.removeprefix("import Expected\nimport Certificate\n"), report


def prove(source, out, package=None, trust=None):
    auto_trust.check_output(out, trust)
    lake_build.build(fixed_source.MODULE, *IMPORTS, stdout=subprocess.DEVNULL)
    preflight(source)
    if package is not None:
        lake_build.build(PROJECTION, stdout=subprocess.DEVNULL)
        proof, report = linked(source, package, trust)
        auto_trust.publish(out, proof, report)
        print("StoredSupply verified. After successful creation at a non-precompile address, "
              "the supply and sum of balances in storage equal the constructor amount "
              "after every finite history of direct calls. No allowance key assumptions.")
        print("Full account book histories still require LP.Separate and PairHistory.Covers.")
        return
    import delivery_closure
    proof = certificate(source)
    with TemporaryDirectory(dir=lake_build.ROOT / ".lake") as folder:
        path = Path(folder) / "BookProof.lean"
        path.write_text(delivery_closure.instrument(proof, "issuance"))
        proc = lake_build.run(lake_build.ROOT, "env", "lean", "--trust=0", str(path),
                              text=True, stdout=subprocess.PIPE)
    if proc.returncode:
        raise ValueError(proc.stdout)
    delivery_closure.validate(proc.stdout, "issuance")
    output = "".join(line for line in proc.stdout.splitlines(keepends=True)
                     if not line.startswith(delivery_closure.PREFIX))
    check_axioms(output, ["SourceClaim.issuedSupply"])
    auto_trust.publish(out, proof, None)
    print("Proved for every valid constructor amount and every finite model history.")
    print("The sum of all balances and the supply both equal the initial amount.")
    print(output, end="")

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
import pair_requests

IMPORTS = ("Hence.DSL.Fixed.Property", "Hence.DSL.Fixed.BalanceRules")
PROJECTION = "Hence.IR.Auto.Batch.PairProjection"
REPLAY = "Hence.IR.Auto.Batch.PairReplay"


def escape_model(program):
    # Remote.Replay reserves the tactic keyword 'model' in a combined export.
    # Use the same quoted identifier in the independent proof and the package.
    return re.sub(r"\bmodel\b", "«model»", program)


def certificate(source):
    header = "".join(f"import {mod}\n" for mod in IMPORTS)
    claim = Path(__file__).with_name("BookSupply.lean.in").read_text()
    return header + escape_model(fixed_source.declarations(source, model_only=True) + "\n" + claim)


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


def history_claim(rows, guarded):
    # The requested list belongs to the independent goal, before the code proof.
    return f"""
namespace Hence.Request
open IR.Auto.Batch FixedRequest HenceSourceBook
set_option maxRecDepth 64000
def requests : List PairScope.Request := [
  {pair_requests.literals(rows, compact=True)}]
def RequestedHistory : Prop :=
  ∃ p router gs reads writes,
    PairCertificate pinnedInit pinnedRuntime p init slots pairBase condition router
      FixedRequest.events methods gs reads writes {guarded} ∧
    PairReplay.Result pinnedInit pinnedRuntime p init slots pairBase condition router
      FixedRequest.events methods gs reads writes {guarded} SourceClaim.Issued requests
end Hence.Request
"""


def history_proof(term, policy):
    return f"""
open IR.Auto.Batch
theorem checkedKeys : PairScope.check (fun k => LP.limit k.1 k.2)
    (PairScope.collect _root_.HenceSourceBook.methods FixedRequest.pairReadIds
      FixedRequest.pairWriteIds (requests.map PairScope.probe)) = true := by native_decide

theorem replayed : RequestedHistory := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, bound, _⟩ := {term}
  have kept := SourceClaim.resolve bound.1.1 bound.2.1 SourceClaim.issuedSupply
  have cert := FixedRequest.certified
  rw [FixedRequest.safe_eq] at cert
  exact ⟨_, _, _, _, _, cert, PairReplay.verify
    (PairHistory.Total.properties (cert.totalAt {policy}) SourceClaim.Issued (SourceClaim.holds kept))
    (by verify_no_peers _root_.HenceSourceBook.methods) checkedKeys⟩
"""


def check_facts(original, report, history):
    facts = report["additional"]
    if history:
        extra = [x for x in facts if x["name"].startswith("Hence.Request.")]
        if (len(extra) != 1 or extra[0]["provider"] != "native_decide" or
                not extra[0]["name"].startswith("Hence.Request.checkedKeys._native.native_decide.ax_")):
            raise ValueError("expected exactly one native proof of the requested pair scope")
        facts = [x for x in facts if x not in extra]
    if facts != original["additional"]:
        raise ValueError("supply transfer changed the package's trusted facts")


def linked(source, package, trust, proof, rows=None):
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
    guarded = "false" if direct else "true"
    lift = template.replace("@GUARDED@", guarded)
    # Replace the unique source declaration block with the independently
    # regenerated proof. Both delivery and issuance refer to that same model.
    header, block, body = files["Expected.lean"].partition(fixed_source.declarations(source))
    if not block or block in body:
        raise ValueError("missing or duplicate account book source binding")
    imports = f"import {PROJECTION}\nimport {fixed_source.MODULE}\n"
    goal = "Delivery ∧ LocalDelivery" if local else "Delivery"
    term = "original.1" if local else "original"
    policy = fixed_pair_certificate.local_policy(" false" if direct else "")
    inventory = "book-local" if local else "book"
    namespaces = ("FixedRequest",)
    extra = claim = witness = ""
    if rows is not None:
        imports += f"import {REPLAY}\n"
        lift += history_claim(rows, guarded)
        extra = history_proof(term, policy)
        claim, witness = " ∧ RequestedHistory", ", replayed"
        namespaces += ("Request",)
    inventory += "-history" if rows is not None else "-stored"
    expected = imports + header + proof + escape_model(body) + lift
    binding = files["Request.lean"]
    if binding.count("theorem delivered :") != 1 or binding.count("#print axioms delivered") != 1:
        raise ValueError("missing package root")
    binding = binding.replace("theorem delivered :", "theorem original :").replace(
        "#print axioms delivered", f"""theorem stored : StoredSupply := by
  have cert := FixedRequest.certified
  rw [FixedRequest.safe_eq] at cert
  exact liftPhysical cert {policy} (by verify_no_peers _root_.HenceSourceBook.methods)

{extra}theorem delivered : ({goal}) ∧ SupplyDelivery ∧ StoredSupply{claim} :=
  ⟨original, liftIssue {term}, stored{witness}⟩
#print axioms delivered""")
    with TemporaryDirectory() as tmp:
        report = auto_trust.check(files, Path(tmp), expected, binding, trust, namespaces,
                                  inventory=inventory)
    if report is None and rows is not None:
        raise ValueError("missing native report for the requested history")
    if report is not None:
        check_facts(json.loads(files["trust.json"]), report, rows is not None)
    # Export the same statements, original proofs and proof of their consequence.
    header, body = fixed_views.certificate_parts(files["Certificate.lean"])
    return header + expected + body + binding.removeprefix("import Expected\nimport Certificate\n"), report


def check_model(proof):
    import delivery_closure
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
    return output


def prove(source, out, package=None, trust=None, *, check=False, requests=None):
    # --check always names a strict model proof. Only an exported combined
    # theorem or the separately verified implementation can use native facts.
    if requests is not None and (package is None or trust != "native"):
        raise ValueError("prove --requests requires --package and --trust native")
    rows = pair_requests.history(requests) if requests is not None else None
    output = auto_trust.ProofOutput(out, None if check else trust, check, "supply property")
    proof = certificate(source)
    output.compare(proof)
    lake_build.build(fixed_source.MODEL_MODULE, *IMPORTS, stdout=subprocess.DEVNULL)
    preflight(source)
    if check or package is None:
        axioms = check_model(proof)
    if package is not None:
        modules = (REPLAY,) if rows is not None else ()
        lake_build.build(fixed_source.MODULE, PROJECTION, *modules, stdout=subprocess.DEVNULL)
        delivery, report = linked(source, package, trust, proof, rows)
        if check:
            output.finish(proof, None)
            notice = ("One extra native check for the requested allowance keys."
                      if rows is not None else "No extra trusted facts.")
            print(f"Verified package using {trust or 'strict'} replay. {notice}")
        else:
            output.finish(delivery, report)
        print("StoredSupply verified. After successful creation at a non-precompile address, "
              "the supply and sum of balances in storage equal the constructor amount "
              "after every finite history of direct calls. No allowance key assumptions.")
        if rows is None:
            print("Full account book histories still require LP.Separate and PairHistory.Covers.")
        else:
            print(f"RequestedHistory verified for {len(rows)} direct calls in order. "
                  "LP.Separate and PairHistory.Covers proved for this sequence. "
                  "Other full account book histories still require those conditions.")
        return
    output.finish(proof, None)
    print("Proved for every valid constructor amount and every finite model history.")
    print("The sum of all balances and the supply both equal the initial amount.")
    print(axioms, end="")

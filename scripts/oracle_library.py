"""Derive a linked view from the exact sources of the adapter and its pure library."""
import json

import binary_source
import formula
import library
import place
import verify


def derive(sender, nonce):
    sender = sender.lower()
    place.intent("sender", sender)
    if not 0 <= nonce <= (1 << 64) - 3:
        raise ValueError("Not enough nonces for two creations")
    lines = formula.lean("--run", "scripts/ComputeCreate.lean", str(int(sender, 16)), str(nonce), "2")
    lib, client = (f"0x{int(line):040x}" for line in lines.splitlines())
    return dict(sender=sender, nonce=nonce, library=lib, client=client)


def extend(files, body, folder, plan):
    name = binary_source.name(body)
    lib = library.package(body, folder, branch=True)
    meter = json.loads(files["meter.json"])
    if meter["assumed"]:
        raise ValueError("With --library the result follows from the library, remove assume")
    prices = json.loads(lib["meter.json"])
    method = json.loads(files["abi.json"])[0]["name"]
    if method not in prices["order"]:
        raise ValueError(f"No method {method} in {name}")
    index = prices["order"].index(method)
    imports = ["import FormalEVM.Proof.OracleBinding"]
    lines = []
    for text in (lib.pop("Certificate.lean"), files["Certificate.lean"]):
        for line in text.splitlines():
            if not line.startswith("import "):
                lines.append(line)
            elif line not in imports:
                imports.append(line)
    extra = ""
    if plan:
        imports.insert(0,"import FormalEVM.Proof.OracleProgram")
        files["plan.json"] = place.encode_plan(plan)
        extra = f"""
theorem program : Proof.OracleClient.Program raw Examples.{name}.sourceBytes
    {plan["sender"]} {plan["nonce"]} dest {plan["client"]} init rt {name}.init {name}.rt
    {meter["selector"]} {meter["creationIntrinsic"]} {meter["deployment"]}
    {prices["creationIntrinsic"]} {prices["deployment"]} :=
  Proof.OracleClient.Bound.program bound (by unfold Proof.OracleClient.Pair; decide +kernel)
"""
    proof = "\n".join(imports + lines) + f"""
namespace FormalEVM.Certificates.Adapter
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

theorem bound : Proof.OracleClient.Bound raw Examples.{name}.sourceBytes dest
    init rt {name}.init {name}.rt {meter["selector"]} {meter["creationIntrinsic"]}
    {meter["deployment"]} {prices["creationIntrinsic"]} {prices["deployment"]} :=
  Proof.OracleClient.bind (s := spec) (r := {name}.row{index}) certified
    {name}.certified (by decide +kernel) Examples.{name}.translated
    (by decide +kernel) (by simp [{name}.rows]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
{extra}end FormalEVM.Certificates.Adapter
"""
    return {**files, "Certificate.lean":proof, **{"library-"+k:v for k,v in lib.items()}}


def obligation(client_goal, body, files, plan):
    """Regenerate both claims from source and artifacts without using the proposed proof."""
    lib = {k.removeprefix("library-"):v for k,v in files.items() if k.startswith("library-")}
    goal, term = verify.library_obligation(body, lib)
    goal = goal.partition("#eval")[0].replace("def Delivery :", "def Installed :")
    term = term.split("Delivery :=", 1)[1].partition("#print")[0].strip()
    client = client_goal[client_goal.index("def raw"):client_goal.index("#eval")]
    client = client.replace("def Delivery :", "def Bare :")
    meter = json.loads(files["meter.json"], object_pairs_hook=verify.unique)
    prices = json.loads(lib["meter.json"], object_pairs_hook=verify.unique)

    def code(k):
        return list(bytes.fromhex(files[k+".hex"]))

    claim = 'Bound raw target.sourceBytes ⟨' + meter["target"] + ',by decide +kernel⟩'
    root = "bound"
    if plan:
        if plan["library"] != meter["target"] or files.get("plan.json") != place.encode_plan(plan):
            raise ValueError("Mismatched library or CREATE sequence")
        claim = (f'Program raw target.sourceBytes {plan["sender"]} {plan["nonce"]} '
                 f'{plan["library"]} {plan["client"]}')
        root = "program"
    return f"""import FormalEVM.Proof.OracleProgram
{goal}
{client}
def Delivery : Prop :=
  Proof.OracleClient.{claim}
    {code("creation")} {code("runtime")} {code("library-creation")} {code("library-runtime")}
    {meter["selector"]} {meter["creationIntrinsic"]} {meter["deployment"]}
    {prices["creationIntrinsic"]} {prices["deployment"]} ∧ Bare ∧ Installed

#eval IO.println ("ABI " ++ (Lean.Json.mkObj [
  ("client", DSL.abiJson (spec.contract {meter["target"]}).abi),
  ("library", DSL.abiJson target.abi)]).compress)
end FormalEVM.Request
""", f"""import Expected
import Certificate
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000
theorem FormalEVM.Request.delivered : FormalEVM.Request.Delivery :=
  ⟨FormalEVM.Certificates.Adapter.{root}, FormalEVM.Certificates.Adapter.certified,
    {term}⟩
#print axioms FormalEVM.Request.delivered
"""


def replay(files, folder, expected, binding):
    # Expected.lean emits the two interfaces together, independently of the generator.
    certificate = {"Certificate.lean":files["Certificate.lean"]}
    abis = json.loads(verify.replay(certificate, folder, expected, binding))
    verify.compare_abi(files, abis["client"])
    files["library-abi.json"] = json.dumps(abis["library"], sort_keys=True, indent=2)+"\n"


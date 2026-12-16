"""Prove key separation for any history accessing only the inferred pair keys."""
import json
import re

import auto_trust


def _object(items):
    result = dict(items)
    if len(result) != len(items):
        raise ValueError("duplicate request field")
    return result


def read(path):
    rows = json.loads(path.read_text(), object_pairs_hook=_object)
    if not isinstance(rows, list) or not rows:
        raise ValueError("--pair-scope needs a nonempty list of requests")
    result = []
    for i, row in enumerate(rows):
        if not isinstance(row, dict) or set(row) not in ({"from", "data"}, {"from", "data", "value"}):
            raise ValueError(f"request {i} needs from, data and optionally value")
        sender, data, value = row["from"], row["data"], row.get("value", 0)
        if not isinstance(sender, str) or not re.fullmatch(r"0x[0-9a-fA-F]{40}", sender):
            raise ValueError(f"request {i} needs a 20-byte from address")
        if not isinstance(data, str) or not re.fullmatch(r"0x(?:[0-9a-fA-F]{2})*", data):
            raise ValueError(f"request {i} needs hex calldata")
        if isinstance(value, str) and re.fullmatch(r"0x[0-9a-fA-F]{1,64}", value):
            value = int(value, 16)
        if type(value) is not int or not 0 <= value < 2**256:
            raise ValueError(f"request {i} needs uint256 value")
        result.append((int(sender, 16), value, bytes.fromhex(data[2:])))
    return result


def literals(rows):
    return ",\n  ".join(f"⟨{sender}, {value}, {list(data)}⟩" for sender, value, data in rows)


def obligation(name, files, trust, rows, suffix):
    dsl = "_root_." + name
    closed = auto_trust.Tactics(trust).closed
    boot, code = (list(bytes.fromhex(files[k+".hex"])) for k in ("creation", "runtime"))
    from fixed_pair_certificate import entry_proof, local_claim
    local = json.loads(files["assumptions.json"])["profile"] == "local"
    mode, total = entry_proof(bytes(code), local)
    inputs = f"""{boot} {code} p {dsl}.init slots pairBase condition
      router events {dsl}.methods gs reads writes{mode}"""
    _, claim, witness = local_claim(dsl, local)
    requests = literals(rows)
    spec = f"""
namespace FormalEVM.Request
open EVM IR DSL.Fixed IR.Auto IR.Auto.Batch FixedRequest
set_option maxRecDepth 64000
def requests : List PairScope.Request := [
  {requests}]
def ScopeDelivery : Prop :=
  ∃ p router gs reads writes,
    Batch.PairCertificate {inputs} ∧
    Batch.PairHistory.Total {inputs} ∧
    {claim}p.allowSuffix = {str(suffix).lower()} ∧
    Batch.PairScope.Covered {dsl}.methods reads writes requests
#eval IO.println ("ABI " ++ abi.json.compress)
end FormalEVM.Request
"""
    proof = f"""
namespace FormalEVM.ScopeProof
open IR.Auto.Batch FixedRequest
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000
theorem covered : PairScope.Covered {dsl}.methods pairReadIds pairWriteIds Request.requests := by
  apply PairScope.requests
  {closed}
end FormalEVM.ScopeProof
"""
    binding = f"""
namespace FormalEVM.Request
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000
theorem delivered : ScopeDelivery := by
  refine ⟨FixedRequest.creationPlan, FixedRequest.router, FixedRequest.groups,
    FixedRequest.pairReadIds, FixedRequest.pairWriteIds, ?_⟩
  rw [← FixedRequest.safe_eq]
  exact ⟨FixedRequest.certified, FixedRequest.certified.{total}, {witness}rfl, ScopeProof.covered⟩
#print axioms delivered
end FormalEVM.Request
"""
    return "import FormalEVM.IR.Auto.Batch.PairScope\n", spec, proof, binding

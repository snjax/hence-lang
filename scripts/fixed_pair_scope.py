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
    return _requests(json.loads(path.read_text(), object_pairs_hook=_object))


def _requests(rows):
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


class _AllowanceRequests(list):
    """One allowance(address,address) probe per key, in declaration order."""
    def __init__(self, keys):
        self.allowances = tuple(keys)
        selector = bytes.fromhex("dd62ed3e")
        super().__init__((0, 0, selector + x.to_bytes(32, "big") + y.to_bytes(32, "big"))
                         for x, y in self.allowances)


def read_link(path):
    """Read raw calls or explicit (owner, spender) keys for a joint delivery."""
    doc = json.loads(path.read_text(), object_pairs_hook=_object)
    if isinstance(doc, list):
        return _requests(doc)
    if not isinstance(doc, dict) or set(doc) != {"allowances"}:
        raise ValueError("expected a request list or an object containing only allowances")
    rows = doc["allowances"]
    if not isinstance(rows, list) or not rows:
        raise ValueError("allowances needs a nonempty list of [owner, spender] pairs")
    keys = {}
    for i, row in enumerate(rows):
        if not isinstance(row, list) or len(row) != 2:
            raise ValueError(f"allowances[{i}] needs [owner, spender]")
        for field, address in zip(("owner", "spender"), row):
            if not isinstance(address, str) or not re.fullmatch(r"0x[0-9a-fA-F]{40}", address):
                raise ValueError(f"allowances[{i}] needs a 20-byte {field} address")
        key = tuple(int(address, 16) for address in row)
        if key in keys:
            raise ValueError(f"allowances[{i}] repeats allowances[{keys[key]}]")
        keys[key] = i
    return _AllowanceRequests(keys)


def link_keys(rows, label, i, name, version, closed):
    """Bind every image's actual pair readers and writers to the declared keys.

    A successful separation check alone could describe the empty set. Check
    the full getter header too, so a selector match cannot substitute another
    ABI. Keep the expected keys independent of the generated probe bytes.
    """
    if not isinstance(rows, _AllowanceRequests):
        return [], [], ""
    methods = f"_root_.{name}.methods"
    keys = ", ".join(f"({x}, {y})" for x, y in rows.allowances)

    def exact(reads, writes):
        return (f"(Batch.TokenPeer.interface .allowance ∈ (pick {methods} {reads}).map (·.header) ∧\n"
                f"      Batch.PairScope.collect {methods} {reads} {writes} "
                f"({label}.map Batch.PairScope.probe) = [{keys}])")

    theorem = f"scopeKeys{i}"
    goal = exact(f"{version}.pairReadIds", f"{version}.pairWriteIds")
    proof = (f"theorem {theorem} : {goal} := by\n"
             f'  first | {closed} | fail "could not verify allowance(address,address) scope for {name}"')
    return [exact(f"rd{i}", f"wr{i}")], [theorem], proof


def literals(rows):
    return ",\n  ".join(f"⟨{sender}, {value}, {list(data)}⟩" for sender, value, data in rows)


def obligation(name, files, trust, rows, suffix, *, source):
    from fixed_views import abi_expression
    dsl = "_root_." + name
    closed = auto_trust.Tactics(trust).closed
    boot, code = (list(bytes.fromhex(files[k+".hex"])) for k in ("creation", "runtime"))
    from fixed_pair_certificate import entry_proof, local_claim
    local = json.loads(files["assumptions.json"])["profile"] == "local"
    mode, total = entry_proof(bytes(code), local)
    inputs = f"""{boot} {code} p {dsl}.init slots pairBase condition
      router events {dsl}.methods gs reads writes{mode}"""
    _, claim, witness = local_claim(dsl, local, source)
    abi_json = abi_expression(name) if re.search(r"\berror\b", source) else "abi.json"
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
    Batch.PairHistory.Callbacks {inputs} ∧
    {claim}p.allowSuffix = {str(suffix).lower()} ∧
    Batch.PairScope.Covered {dsl}.methods reads writes requests
#eval IO.println ("ABI " ++ {abi_json}.compress)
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
  exact ⟨FixedRequest.certified, FixedRequest.certified.{total},
    IR.Auto.Batch.PairHistory.Total.reentry (FixedRequest.certified.{total}), {witness}rfl, ScopeProof.covered⟩
#print axioms delivered
end FormalEVM.Request
"""
    return "import FormalEVM.IR.Auto.Batch.PairScope\n", spec, proof, binding

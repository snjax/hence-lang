"""Link a Fixed client's readWord and requireTrue calls to a certified Accounts package.

Both source files are trusted Lean. Both packages are regenerated locally.
For each request the theorem relates the child frame to the provider's
actual DSL endpoint. It requires a represented account book at the call,
plus agreement at the requested key for a two-address lookup or spend.
A mutable request additionally requires the supply invariant.

    python3 scripts/fixed_accounts_link.py Units.lean client Permissions.lean book --out Joint.lean --trust native
"""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import account_package
import auto_trust
from fixed_upgrade import scope, scoped_abi
import fixed_views as views

MODULES = ("IR.Auto.Remote.Scanned", "IR.Auto.Batch.AccountPeer", "IR.Auto.InferRemote",
           "IR.Auto.InferSends", "DSL.Fixed.Read")


def assemble(item, peer, trust):
    imports, parts, proofs, specs, names, abi = scope([item], ["Client"], MODULES)
    (_, _, boot, code, mode), = specs
    if mode != "TotalWithPeers":
        raise ValueError("expected a Fixed client with external requests")
    client = "_root_." + names[0]
    # Keep the provider's declarations, code literals and source invariant
    # intact. Only combine the two ABI reports and rename the final theorem.
    for line in peer["Expected.lean"].splitlines():
        if line.startswith("import "):
            imports[line] = None
        elif line != '#eval IO.println ("ABI " ++ publicABI.compress)':
            parts.append(line)
    abi.append(json.loads(peer["abi.json"]))
    proofs.append(peer["Certificate.lean"].removeprefix("import Expected\n"))
    proofs.append(peer["Request.lean"].removeprefix("import Expected\nimport Certificate\n")
                  .replace("theorem delivered :", "theorem provider :").replace("#print axioms delivered", ""))
    inputs = f"""
namespace FormalEVM.Request
open EVM DSL.Fixed IR.Auto IR.Auto.Batch IR.Auto.FrameProof
set_option maxRecDepth 64000
def targets (s : {client}.State) :=
  (infer_targets {client}.methods using Client.slots at s) ++
  (infer_call_targets {client}.methods using Client.slots at s)
def queries := infer_interfaces {client}.methods using Client.slots
def calls := infer_call_interfaces {client}.methods using Client.slots
def requests := queries ++ calls
def Joint : Prop :=
  ∃ p inv router groups,
    Timed.Certified {boot} {code} p {client}.init Client.slots inv router
      Client.events {client}.methods groups (Views.ready Client.slots inv) ∧
    (∀ a, inv a → Client.condition a) ∧
    Checked ∧
    FixedPeers targets {client}.methods ∧ Interfaces requests {client}.methods ∧
    AccountPeer.Values queries code columns methods ∧
    AccountPeer.Effects calls code columns methods ∧
    Remote.Local.Serves requests code ∧
    Timed.TotalWithCatalog {boot} {code} p {client}.init Client.slots inv router
      {client}.methods groups (Views.ready Client.slots inv) targets [code]
#eval IO.println ("ABI " ++ (Lean.toJson [{scoped_abi(item[0], client, "Client")}, publicABI]).compress)
end FormalEVM.Request
"""
    closed = auto_trust.Tactics(trust).closed
    glue = f"""
namespace FormalEVM.AccountLink
open EVM DSL.Fixed IR.Auto IR.Auto.Batch IR.Auto.FrameProof Request
set_option maxRecDepth 64000
set_option maxHeartbeats 30000000

theorem uses : FixedPeers targets {client}.methods ∧ Interfaces requests {client}.methods := by
  verify_interfaces {client}.methods with targets and requests
    [queries, calls, List.nil_append, List.cons_append, readWord, transfer, transferFrom, send, unchanged]
    [queries, calls, List.nil_append, List.cons_append, readWord, transfer, transferFrom, send, unchanged]

theorem values : AccountPeer.Values queries code columns methods :=
  AccountPeer.values issued.runtime (by {closed})

theorem effects : AccountPeer.Effects calls code columns methods :=
  AccountPeer.effects issued.runtime issued.stable (by {closed})

theorem serves : Remote.Local.Serves requests code :=
  Remote.Local.servesAll (Remote.TotalImage.scanned (by {closed}))

theorem verified : Joint := by
  refine ⟨_, _, _, _, Client.certified, fun _ h => h.2, provider, uses.1, uses.2, values, effects, serves, ?_⟩
  apply Client.certified.totalWithCatalog uses.1 uses.2
  intro other mem
  rcases List.mem_singleton.mp mem with rfl
  exact serves
end FormalEVM.AccountLink
"""
    binding = """
namespace FormalEVM.Request
theorem delivered : Joint := AccountLink.verified
#print axioms delivered
end FormalEVM.Request
"""
    return json.dumps(abi), "\n".join([*imports, *parts, inputs]), "\n".join([*proofs, glue]), binding


def replay(item, peer, trust):
    abi, expected, proof, binding = assemble(item, peer, trust)
    with TemporaryDirectory() as folder:
        files = {"Certificate.lean": "import Expected\n" + proof, "abi.json": abi}
        report = auto_trust.check(files, Path(folder), expected,
                                  "import Expected\nimport Certificate\n" + binding,
                                  trust, ("Client", "AccountLink"))
    return expected + proof + binding, report


def link(client, package, peer, peer_package, out=None, *, trust=None):
    auto_trust.check_output(out, trust)
    views.validate("verify", client, package, trust)
    views.build_modules(*views.MIXED, *MODULES)
    program = client.read_text()
    files = views.generate_package("verify", client, package, trust, program, mixed_built=True)
    provider = account_package.run("verify", peer, peer_package)
    proof, report = replay((program, client.stem, files), provider, trust)
    views.finish("verify", client, package, trust, files, views.replay(files, trust))
    account_package.compare(peer_package, provider)
    auto_trust.publish(out, proof, report)
    print("Verified external account reads and actions. Targets must be ordinary addresses with the "
          "verified runtime. DSL effects require a represented book, agreement at each read or spent pair, "
          "and conservation for writes.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for path in ("client", "package", "peer", "peer_package"):
        parser.add_argument(path, type=Path)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--trust", choices=auto_trust.POLICIES)
    link(**vars(parser.parse_args()))
